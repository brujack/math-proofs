# worker-probes

A core-only request fixture for `tests/test_worker.py`: the files a client would send
for a project `worker-probes` (library `WorkerProbes`). `forbidden.json` bans
`Nat.add_comm`; `Helper.lean` (a `module` file) and `Alias.lean` reach the ban;
`Main.lean` holds the target `headline`, left as `sorry`. The tests copy these files
and vary them per case.
