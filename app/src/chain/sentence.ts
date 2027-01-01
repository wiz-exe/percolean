import type { Failure, Step } from "percolean-sdk";

/// From the first byte that is sent until the network has an answer. A second order in that time could be done twice.
export const LOST = "The network stopped answering. The transaction can still go through, so look at it before you try again.";

/// The next click looks at it itself, so that nothing is done twice.
export const AFTER_ALL = "Your last transaction went through after all, so nothing was sent now.";

/// What to say if the programs or the network refused a transaction.
export const sentenceFor = ({ code, sentence }: Failure): string => (code === "NoAnswer" ? LOST : sentence);

/// How the browsers, the server of this site (by the number of its answer) and a node say that there is no answer.
const SILENCE = /fetch|load failed|network|offline|connection|time(d )?out|abort|^\d{3}\b|context slot|blockhash|node is/i;

/// What to say if something else went wrong in this step.
export function sentenceOf(problem: unknown, step: Step | undefined): string {
  // the errors of the wallet adapter often have only a name
  const text = problem instanceof Error ? problem.message || problem.name : String(problem);
  if (step === "sending" || step === "confirming") return LOST;
  if (step === "signing" && /reject|denied|declin|cancel|closed/i.test(text)) return "You declined in the wallet.";
  if (step === "signing" && /not ?connected|disconnected/i.test(text)) return "The wallet is not connected any more. Connect it again.";
  if (text.startsWith("429")) return "The network is busy. Wait a minute and try again.";
  if (SILENCE.test(text)) return "Could not reach the network. Try again.";
  if (step === "signing") return `The wallet could not sign: ${text.slice(0, 160)}`;
  return `Something failed on this page. Reload it and try again. (${text.slice(0, 160)})`;
}
