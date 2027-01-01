"""A Solana node for the tests of the SDK and of the keeper: the bank of tests/lib/world.py behind the JSON-RPC that web3.js speaks.

It takes a free port on this computer, prints it as the first line with the addresses of the programs and whether Raydium's is there too,
and ends when its standard input closes. A slot passes with every transaction, and each time that somebody asks for a slot that is still
to come. A blockhash never expires. Methods that a node does not have, for the tests:

    bankUser(lamports)         a wallet with so much SOL: the 64 bytes of its key
    bankNext(slots)            time passes
    bankClock(ms)              from now on a slot passes every so many milliseconds by itself
    bankTable(addresses)       a lookup table with these addresses
    bankWrite(key, at, bytes)  an account has other bytes there
    bankCount()                how many transactions were sent
"""
import base64
import json
import sys
import threading
from collections import defaultdict
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from time import sleep

sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent / "tests"))

from solders.account import Account
from solders.address_lookup_table_account import ID as TABLES, AddressLookupTable
from solders.message import MessageV0
from solders.pubkey import Pubkey
from solders.transaction import VersionedTransaction
from solders.transaction_metadata import FailedTransactionMetadata
from solders.transaction_status import InstructionErrorCustom, TransactionErrorInstructionError

from lib.world import SOL, World

GENESIS = 1_790_000_000
B58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"


def base58(data: bytes) -> str:
    n, out = int.from_bytes(data, "big"), ""
    while n:
        n, digit = divmod(n, 58)
        out = B58[digit] + out
    return "1" * (len(data) - len(data.lstrip(b"\0"))) + out


def bytes_of(text: str) -> bytes:
    """Back from base58, in any length."""
    n = 0
    for digit in text:
        n = n * 58 + B58.index(digit)
    return bytes(len(text) - len(text.lstrip("1"))) + n.to_bytes((n.bit_length() + 7) // 8, "big")


def name_of(error) -> object:
    """An error as the JSON of a node has it."""
    if error is None:
        return None
    if isinstance(error, TransactionErrorInstructionError):
        inner = error.err
        why = {"Custom": inner.code} if isinstance(inner, InstructionErrorCustom) else name_of(inner)
        return {"InstructionError": [error.index, why]}
    return str(error).split(".")[-1].split("(")[0].removeprefix("TransactionError")


class Refused(Exception):
    def __init__(self, code: int, message: str):
        super().__init__(message)
        self.code = code


class Node:
    def __init__(self) -> None:
        self.w = World(check=False)
        self.w.vm.with_transaction_history(0)
        self.w.vm.with_blockhash_check(False)
        self.lock = threading.Lock()
        self.first = self.w.slot
        self.sent: dict[str, dict] = {}
        self.touched: dict[str, list[str]] = defaultdict(list)

    @property
    def context(self) -> dict:
        return {"slot": self.w.slot}

    def time(self, slot: int) -> int:
        return GENESIS + (slot - self.first) * 2 // 5

    def next(self, slots: int = 1) -> None:
        self.w.next(slots)
        clock = self.w.vm.get_clock()
        clock.unix_timestamp = self.time(clock.slot)
        self.w.vm.set_clock(clock)

    def reach(self, config: dict) -> None:
        if config.get("minContextSlot", 0) > self.w.slot:
            self.next()
            raise Refused(-32016, "Minimum context slot has not been reached")

    # accounts

    def account(self, address: str) -> dict | None:
        found = self.w.vm.get_account(Pubkey.from_string(address))
        return self.shown(found) if found and found.lamports else None

    @staticmethod
    def shown(a: Account) -> dict:
        return {"lamports": a.lamports, "owner": str(a.owner), "executable": a.executable, "rentEpoch": 0, "space": len(a.data),
                "data": [base64.b64encode(bytes(a.data)).decode(), "base64"]}

    def getMultipleAccounts(self, keys: list[str], config: dict) -> dict:
        if len(keys) > 100:
            raise Refused(-32602, "Too many inputs provided; max 100")
        self.reach(config)
        return {"context": self.context, "value": [self.account(key) for key in keys]}

    def getAccountInfo(self, key: str, _config: dict) -> dict:
        return {"context": self.context, "value": self.account(key)}

    def getProgramAccounts(self, program: str, config: dict) -> list:
        def fits(data: bytes) -> bool:
            for rule in config.get("filters", []):
                if "dataSize" in rule and len(data) != rule["dataSize"]:
                    return False
                if "memcmp" in rule:
                    at, wanted = rule["memcmp"]["offset"], bytes_of(rule["memcmp"]["bytes"])
                    if data[at:at + len(wanted)] != wanted:
                        return False
            return True

        found = self.w.vm.get_program_accounts(Pubkey.from_string(program))
        return [{"pubkey": str(key), "account": self.shown(a)} for key, a in found if a.lamports and fits(bytes(a.data))]

    # transactions

    def getLatestBlockhash(self, _config: dict) -> dict:
        value = {"blockhash": str(self.w.vm.latest_blockhash()), "lastValidBlockHeight": self.w.slot + 150}
        return {"context": self.context, "value": value}

    def getBlockHeight(self, _config: dict | None = None) -> int:
        return self.w.slot

    def getSlot(self, _config: dict | None = None) -> int:
        return self.w.slot

    def getBlockTime(self, slot: int) -> int:
        return self.time(slot)

    def simulateTransaction(self, raw: str, config: dict) -> dict:
        tx = VersionedTransaction.from_bytes(base64.b64decode(raw))
        m = tx.message
        assert config.get("replaceRecentBlockhash") and not config.get("sigVerify")
        self.reach(config)
        fresh = MessageV0(m.header, m.account_keys, self.w.vm.latest_blockhash(), m.instructions, m.address_table_lookups)
        self.w.vm.with_sigverify(False)
        result = self.w.vm.simulate_transaction(VersionedTransaction.populate(fresh, tx.signatures))
        self.w.vm.with_sigverify(True)
        meta = result.meta()
        error = name_of(result.err()) if isinstance(result, FailedTransactionMetadata) else None
        value = {"err": error, "logs": meta.logs(), "unitsConsumed": meta.compute_units_consumed()}
        return {"context": self.context, "value": value}

    def sendTransaction(self, raw: str, _config: dict) -> str:
        data = base64.b64decode(raw)
        if len(data) > 1232:
            raise Refused(-32602, f"VersionedTransaction too large: {len(data)} bytes")
        tx = VersionedTransaction.from_bytes(data)
        signature = str(tx.signatures[0])
        if signature in self.sent:
            return signature
        keys = list(tx.message.account_keys)
        loaded: dict[str, list[str]] = {"writable": [], "readonly": []}
        for lookup in getattr(tx.message, "address_table_lookups", []):
            table = AddressLookupTable.deserialize(self.w.vm.get_account(lookup.account_key).data).addresses
            loaded["writable"] += [str(table[n]) for n in lookup.writable_indexes]
            loaded["readonly"] += [str(table[n]) for n in lookup.readonly_indexes]
        result = self.w.vm.send_transaction(tx)
        failed = isinstance(result, FailedTransactionMetadata)
        meta = result.meta() if failed else result
        error = name_of(result.err()) if failed else None
        compiled = lambda ix: {"programIdIndex": ix.program_id_index, "accounts": list(ix.accounts), "data": base58(bytes(ix.data))}
        inner = [{"index": n, "instructions": [compiled(one.instruction()) | {"stackHeight": one.stack_height()} for one in group]}
                 for n, group in enumerate(meta.inner_instructions()) if group]
        header = tx.message.header
        self.sent[signature] = {
            "slot": self.w.slot, "blockTime": self.time(self.w.slot), "version": 0,
            "meta": {"err": error, "fee": 5000, "innerInstructions": inner, "preBalances": [], "postBalances": [],
                     "logMessages": meta.logs(), "loadedAddresses": loaded, "computeUnitsConsumed": meta.compute_units_consumed()},
            "transaction": {"signatures": [str(s) for s in tx.signatures], "message": {
                "accountKeys": [str(key) for key in keys], "recentBlockhash": str(tx.message.recent_blockhash),
                "header": {"numRequiredSignatures": header.num_required_signatures,
                           "numReadonlySignedAccounts": header.num_readonly_signed_accounts,
                           "numReadonlyUnsignedAccounts": header.num_readonly_unsigned_accounts},
                "instructions": [compiled(ix) for ix in tx.message.instructions], "addressTableLookups": []}}}
        for key in {str(key) for key in keys} | {*loaded["writable"], *loaded["readonly"]}:
            self.touched[key].append(signature)
        self.next()
        self.w.vm.expire_blockhash()
        return signature

    def getSignatureStatuses(self, signatures: list[str], _config: dict | None = None) -> dict:
        def status(one: str) -> dict | None:
            tx = self.sent.get(one)
            return tx and {"slot": tx["slot"], "confirmations": 1, "err": tx["meta"]["err"], "confirmationStatus": "confirmed"}
        return {"context": self.context, "value": [status(one) for one in signatures]}

    def getSignaturesForAddress(self, address: str, config: dict) -> list:
        found = self.touched[address][::-1]
        if "before" in config:
            found = found[found.index(config["before"]) + 1:]
        if "until" in config:
            found = found[:found.index(config["until"])] if config["until"] in found else found
        page = {s: self.sent[s] for s in found[:config.get("limit", 1000)]}
        return [{"signature": s, "slot": tx["slot"], "blockTime": tx["blockTime"], "err": tx["meta"]["err"], "memo": None}
                for s, tx in page.items()]

    def getTransaction(self, signature: str, config: dict) -> dict | None:
        assert config["maxSupportedTransactionVersion"] == 1
        return self.sent.get(signature)

    # for the tests

    def bankUser(self, lamports: int) -> list[int]:
        key = self.w.new_key()
        self.w.give(key.pubkey(), lamports)
        return list(bytes(key))

    def bankNext(self, slots: int) -> int:
        self.next(slots)
        self.w.vm.expire_blockhash()
        return self.w.slot

    def bankClock(self, ms: int) -> None:
        def tick() -> None:
            while True:
                sleep(ms / 1000)
                with self.lock:
                    self.next()

        threading.Thread(target=tick, daemon=True).start()

    def bankTable(self, addresses: list[str]) -> str:
        address = self.w.new_key().pubkey()
        # state 1, never deactivated, extended at slot 0, no authority
        head = (1).to_bytes(4, "little") + b"\xff" * 8 + bytes(44)
        self.w.vm.set_account(address, Account(SOL, head + b"".join(bytes(Pubkey.from_string(a)) for a in addresses), TABLES))
        self.bankNext(1)
        return str(address)

    def bankWrite(self, key: str, at: int, new: list[int]) -> None:
        address = Pubkey.from_string(key)
        a = self.w.vm.get_account(address)
        data = bytes(a.data)
        self.w.vm.set_account(address, Account(a.lamports, data[:at] + bytes(new) + data[at + len(new):], a.owner))

    def bankCount(self) -> int:
        return len(self.sent)


def serve() -> None:
    node = Node()

    class Handler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def do_POST(self) -> None:
            ask = json.loads(self.rfile.read(int(self.headers["content-length"])))
            answer = {"jsonrpc": "2.0", "id": ask["id"]}
            try:
                with node.lock:
                    answer["result"] = getattr(node, ask["method"])(*ask.get("params", []))
            except Refused as problem:
                answer["error"] = {"code": problem.code, "message": str(problem)}
            except Exception as problem:  # a mistake in this file: the test must see it
                answer["error"] = {"code": -32603, "message": f"{ask['method']}: {problem!r}"}
            body = json.dumps(answer).encode()
            self.send_response(200)
            self.send_header("content-type", "application/json")
            self.send_header("content-length", str(len(body)))
            self.end_headers()
            self.wfile.write(body)

        def log_message(self, *_args) -> None:
            pass

    ThreadingHTTPServer.request_queue_size = 128  # connections that wait; more than five come at once
    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    threading.Thread(target=server.serve_forever, daemon=True).start()
    w = node.w
    first = {"port": server.server_address[1], "pad": str(w.pad_id), "core": str(w.core_id), "raydium": w.has_raydium}
    print(json.dumps(first), flush=True)
    sys.stdin.read()


if __name__ == "__main__":
    serve()
