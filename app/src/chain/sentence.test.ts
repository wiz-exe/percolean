import assert from "node:assert/strict";
import { test } from "node:test";
import { explain } from "percolean-sdk";
import { LOST, sentenceFor, sentenceOf } from "./sentence.ts";

const aborted = new Error("The operation was aborted due to timeout");
const problems = [new Error("fetch failed"), aborted, new TypeError("x is undefined"), "network"];

test("nobody is told to try again while his transaction can still go through", () => {
  for (const problem of problems) {
    for (const step of ["sending", "confirming"] as const) assert.equal(sentenceOf(problem, step), LOST);
  }
  assert.equal(sentenceFor({ code: "NoAnswer", sentence: explain("NoAnswer") }), LOST);
  assert.match(LOST, /can still go through/);
  assert.doesNotMatch(LOST, /Try again/);
});

test("what went wrong before is said as it is", () => {
  assert.equal(sentenceOf(new Error("User rejected the request."), "signing"), "You declined in the wallet.");
  assert.equal(sentenceOf(new Error("locked"), "signing"), "The wallet could not sign: locked");
  for (const name of ["WalletNotConnectedError", "WalletDisconnectedError"]) {
    const gone = Object.assign(new Error(), { name });
    assert.equal(sentenceOf(gone, "signing"), "The wallet is not connected any more. Connect it again.");
  }
  assert.equal(
    sentenceOf(new TypeError("x is undefined"), undefined),
    "Something failed on this page. Reload it and try again. (x is undefined)",
  );
  assert.equal(sentenceFor({ code: 1021, sentence: explain(1021) }), explain(1021));
});

test("no answer is no answer, in whose words ever", () => {
  const words = [
    // Chrome, Safari, Firefox, Node
    "Failed to fetch",
    "signal timed out",
    "Load failed",
    "The network connection was lost.",
    "The Internet connection appears to be offline.",
    "NetworkError when attempting to fetch resource.",
    "The operation was aborted due to timeout",
    "fetch failed",
    // what web3.js makes of an answer of this site, with HTTP/1.1 and HTTP/2
    "502 Bad Gateway: ",
    "502 : ",
    "403 : ",
    "500 Internal Server Error: FUNCTION_INVOCATION_FAILED",
    // and of a node
    "failed to get latest blockhash: Node is behind by 151 slots",
    "failed to simulate transaction: Minimum context slot has not been reached",
  ];
  for (const text of words) {
    for (const step of [undefined, "simulating", "signing"] as const) {
      assert.equal(sentenceOf(new Error(text), step), "Could not reach the network. Try again.", text);
    }
  }
  for (const text of ["429 Too Many Requests: ", "429 : "]) {
    assert.equal(sentenceOf(new Error(text), "simulating"), "The network is busy. Wait a minute and try again.");
  }
});
