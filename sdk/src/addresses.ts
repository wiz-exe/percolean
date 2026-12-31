/** Where everything is (SPEC 5.1). Every address follows from the two programs, the mint of the quote token and a few keys. */
import { PublicKey } from "@solana/web3.js";

export const SYSTEM_PROGRAM = new PublicKey("11111111111111111111111111111111");
export const TOKEN_PROGRAM = new PublicKey("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
export const ATA_PROGRAM = new PublicKey("ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
export const METADATA_PROGRAM = new PublicKey("metaqbxxUerdq28cj1RbAWkYQm3ybzjb6a8bt518x1s");
export const INSTRUCTIONS_SYSVAR = new PublicKey("Sysvar1nstructions1111111111111111111111111");
/** 32 zero bytes: no key. */
export const NOBODY = PublicKey.default;

/** The accounts of one coin. */
export type Places = {
  readonly mint: PublicKey;
  readonly coin: PublicKey;
  readonly coinVault: PublicKey;
  readonly usdcVault: PublicKey;
  readonly hand: PublicKey;
  readonly market: PublicKey;
  readonly maker: PublicKey;
};

const text = new TextEncoder();

function find(program: PublicKey, tag: string, ...seeds: Uint8Array[]): PublicKey {
  return PublicKey.findProgramAddressSync([text.encode(tag), ...seeds], program)[0];
}

export class Addresses {
  readonly pad: PublicKey;
  readonly core: PublicKey;
  readonly quoteMint: PublicKey;
  readonly config: PublicKey;
  readonly dex: PublicKey;
  readonly coreVault: PublicKey;
  readonly #places = new Map<string, Places>();

  constructor(pad: PublicKey, core: PublicKey, quoteMint: PublicKey) {
    this.pad = pad;
    this.core = core;
    this.quoteMint = quoteMint;
    this.config = find(pad, "conf");
    this.dex = find(pad, "dexa");
    this.coreVault = find(core, "dvlt", this.dex.toBytes());
  }

  /** The accounts of a coin. They are computed once. */
  of(mint: PublicKey): Places {
    const known = this.#places.get(mint.toBase58());
    if (known) return known;
    const place = (tag: string) => find(this.pad, tag, mint.toBytes());
    const places = {
      mint,
      coin: place("coin"),
      coinVault: place("cvlt"),
      usdcVault: place("uvlt"),
      hand: place("hand"),
      market: place("mrkt"),
      maker: place("make"),
    };
    this.#places.set(mint.toBase58(), places);
    return places;
  }

  /** `salt`: 32 bytes that the creator chooses. */
  mint(creator: PublicKey, salt: Uint8Array): PublicKey {
    return find(this.pad, "mint", creator.toBytes(), salt);
  }

  portfolio(user: PublicKey): PublicKey {
    return find(this.pad, "pfol", user.toBytes());
  }

  /** The associated token account. */
  tokens(owner: PublicKey, mint: PublicKey): PublicKey {
    return PublicKey.findProgramAddressSync([owner.toBytes(), TOKEN_PROGRAM.toBytes(), mint.toBytes()], ATA_PROGRAM)[0];
  }

  /** The Metaplex account with the name of a coin. */
  metadata(mint: PublicKey): PublicKey {
    return find(METADATA_PROGRAM, "metadata", METADATA_PROGRAM.toBytes(), mint.toBytes());
  }
}
