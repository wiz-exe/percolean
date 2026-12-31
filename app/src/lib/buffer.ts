/// web3.js and the SDK use Buffer, which browsers do not have. Import this before both.
import { Buffer } from "buffer";

const place = globalThis as { Buffer?: typeof Buffer };
place.Buffer ??= Buffer;

export {};
