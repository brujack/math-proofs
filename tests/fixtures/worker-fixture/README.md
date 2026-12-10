# worker-fixture

A core-only project (library `WorkerFixture`) that `worker_client.py selftest` sends to a
worker as project `worker-fixture` (R11, R31). `forbidden.json` bans `Nat.add_comm`;
`WorkerFixture/Main.lean` holds the target `headline`, left as `sorry`. The selftest's
known-good candidate is `fun n => Nat.add_zero n`; its citing candidate reaches
`Nat.add_comm` and must be refused at step `forbidden`.
