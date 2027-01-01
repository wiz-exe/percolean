/**
 * Sends the protocol's fees of every coin to the treasury of the config, also those that wait on Raydium. Anybody may do that, and they can
 * go nowhere else. The key of the keeper pays for the transactions.
 *
 *   node scripts/mainnet/fees.ts [<leave coins out that owe less than this much SOL>]
 *
 *   MAINNET_RPC   a node to use instead of the public one
 */
import { LAMPORTS, PublicKey, actions, listCoins, openLaunchpad, readNames, readRaydium } from "../../sdk/src/index.ts";
import { connect, hide, readKey, readNetwork, sendAs, sol } from "./common.ts";

const least = BigInt(Math.round(Number(process.argv[2] ?? 0.01) * Number(LAMPORTS)));

const [rpc, network, payer] = [connect(), readNetwork(), readKey("keeper")];
const { at, config } = await openLaunchpad(rpc, new PublicKey(network.pad), new PublicKey(network.core));
const coins = await listCoins(rpc, at);
const mints = coins.map(({ coin }) => coin.mint);
const [names, pools] = await Promise.all([readNames(rpc, at, mints), readRaydium(rpc, at, mints)]);

let sum = 0n;
for (const [i, state] of coins.entries()) {
  const name = names[i]?.symbol ?? mints[i]!.toBase58();
  const claim = actions.claimProtocol(at, state, config, pools[i]!, payer.publicKey);
  // refused: nothing is owed, or the vault needs the money
  if ("error" in claim || claim.amount < least) continue;
  try {
    await sendAs(rpc, [payer], claim.instructions);
    sum += claim.amount;
    console.log(`${name}: ${sol(claim.amount)}`);
  } catch (problem) {
    console.log(`${name}: ${hide(problem instanceof Error ? problem.message.split("\n")[0]! : String(problem))}`);
  }
}
console.log(`${sol(sum)} went to ${config.treasury}`);
