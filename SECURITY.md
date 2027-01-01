# Security

Both programs hold the money of others, and nobody has audited them. If you know a way to take that money, to lock it, or to make a program
do what [SPEC.md](SPEC.md) rules out, tell us before anybody else learns of it.

**Send a private message to [@wizexe](https://x.com/wizexe) on X.** Please open no issue for it.

Say which instructions and accounts it takes, what it costs and what it brings. Best is a test: [tests](tests) runs both programs in one
process, and [docs/LOCAL.md](docs/LOCAL.md) starts a whole chain with play money. Do not try it out with the money of others.

| What | Where |
|---|---|
| The launchpad, `Ftu4qfmHuaCiL3edJbx21QQG7P4iZeaEXApJg1u8KTLB` | [programs/pad](programs/pad) |
| Percolator Core, `9dY6mvKc2Douq8DwpLtu7rdurYsagsrs2LTHgjRu2q2` | [programs/core](programs/core) |
| The site [percolean.dev](https://percolean.dev), the keeper, the SDK | [app](app), [keeper](keeper), [sdk](sdk) |

[SPEC.md](SPEC.md), section 8, names the risks that belong to the design, and [docs/ATTACKS.md](docs/ATTACKS.md) the attacks that we have
looked for. What is in there is known. A hole in Percolator itself or in the compiler also concerns
[percolator-lean](https://github.com/aeyakovenko/percolator-lean) and [lean-svm](https://github.com/aeyakovenko/lean-svm).
