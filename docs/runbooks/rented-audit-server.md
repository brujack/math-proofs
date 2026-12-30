# Runbook: auditing with a rented server

Some audit jobs need more memory than the two home machines (`claude` and the workstation) have.
Those jobs run on a rented server, which costs money while it is on.
This page is the order of work and the rules.

It was written for the OpenAI weak BSD audit (`openai-bsd`).
The rules come from the [design spec](../superpowers/specs/2026-12-26-openai-bsd-audit-design.md)
(sections 4 and 5) and from [ADR-0008](../adr/0008-proof-claims-are-measured-not-asserted.md).

Words used here:

- **Home run:** a `make audit` run on `claude` or the workstation.
- **Away job:** a job that a home run did not run and left for another machine: C9, C15 or one C10 module.
- **Package:** the directory of files that the away jobs read. It is all the other machine gets.
- **Record:** the copy of a result under `docs/audits/<family>/`. A record counts once it is merged.
- **Job hash:** the hash of one job's list: its files, their hashes and how the checker is started.
- **Paid job:** a job that ran on a rented server.

The rented server is started by a command in the operator's lab repo. This repo holds no code for it
and no credentials. The lab allows one server at a time.

## Order of the paid work

1. Finish the tool.
2. Rehearse it on Fibonacci, at home and then on a small rented server.
3. Do the home runs, record them and merge the records.
4. Rent each planned server once.

The rehearsal, and the one restart of a lost spot server, come on top of "once".

## Before you rent

### Prepare a machine

Install what [`audits/host.json`](../../audits/host.json) lists: the operating system, the packages,
the settings, and enough memory and disk. `make audit-away` needs bubblewrap, a systemd user session,
python3, make and git. It needs no elan and no `lake`. It also needs a checkout of this repo with no
uncommitted changes.

`make audit-away` also refuses a machine whose `vm.max_map_count` is below twice the number of files
in its largest job. The refusal names the number needed. `audits/host.json` does not state this
setting, so check it with `sysctl vm.max_map_count`.

A home run needs the audit toolchain and Mathlib builds first:

```bash
make audit-toolchain TOOLCHAIN=<toolchain>   # v4.33.0 before v4.36.0
make audit-mathlib FAMILY=<family>
```

### Rehearse on Fibonacci (free, then small)

1. Make a Fibonacci run that leaves C9, C15 and one module away:
   `make audit FAMILY=fib AWAY=C9,C15,<module>`
2. Pack it: `make audit-pack RUN=<run directory> OUT=<new directory>`
3. On the workstation, with the elan toolchains and the audit cache hidden, run the three jobs with
   small limits. All three must be `pass`:

   ```bash
   make audit-away PACKAGE=<directory> HOST_NOTE=own ONLY=C9,C15 LIMITS=C9=16,C15=16 TOGETHER=1
   make audit-away PACKAGE=<directory> HOST_NOTE=own ONLY=<module> LIMITS=<module>=16
   ```

4. Record and render those results in a scratch clone, never in this repo's records.
5. Run the same package again with one fault at a time, as a lost server would cause it.
6. Run the same package the same way on a small rented server with the image of the real audit.
   All three jobs must be `pass`. Read that server's `systemd-oomd` state and settings.

The spec's items V4 and V5 give the full lists.

The rehearsal at home was done on 2026-12-28, from `a448224`. All three jobs passed on both home
machines with an empty home directory and no Lean tool on `PATH`, and still recorded after a script
that runs and one that judges had changed. In a scratch clone the family page read "Passed on two
processor models". A killed checker, a killed runner, a package or result file cut short and a full
result disk never gave a `pass`; the finished jobs stayed usable.

The rehearsal on a rented server was done the same day on an `r8a.4xlarge` (AMD EPYC 9R45) with the
image `ami-0cd15015ac3ef36a9`. All three jobs passed in 79 s, the whole visit took under 10 minutes
and cost about 0.23 USD. `systemd-oomd` is not installed on that image. The results were recorded and
rendered in the scratch clone.

### Home runs

On each home machine, from the same commit of this repo:

```bash
# claude
make audit FAMILY=openai-bsd AWAY=OAI.NumberTheory.BSD.RADCOM.ST.Frob
# workstation
make audit FAMILY=openai-bsd AWAY=C9,C15,OAI.NumberTheory.BSD.RADCOM.ST.Frob
```

- Do not start one family on both home machines in the same second. A run is named by its start
  time to the second, and a record is never overwritten, so the second one could not be recorded.
- Results are under `~/.cache/math-proofs/audit/runs/<family>/<stamp>/`. A finished BSD run takes
  70 GB there: check the free space first.
- When a challenge file is new or changed, compare every challenge with a built solution before the
  run, as the spec's V10 says. It takes minutes. On 2026-12-28 both runs failed after hours on a
  statement whose text matched and whose compiled type did not.
- A run that passes everything it ran, with work left away, ends with the verdict `away`.

Then record each run on the machine that made it:

```bash
make audit-record RUN=<run directory>
```

Commit the new files under `docs/audits/openai-bsd/` and merge them. **Do this before renting.**
Make one pull request per run: a BSD record is 28 MB, and GitGuardian did not scan a pull request
with two of them (55.6 MB), which fails the merge gate.
Away results are matched against the home records at `origin/master`.

From the start of the first home run until its record is merged, merge no pull request that changes a
file the run attests: `scripts/audit_external.py`, the scripts and `audits/` files its
`results.json` lists under `inputs`. `make audit-record` refuses a run whose inputs differ from
`origin/master`, and the run would have to be made again.

**Record a `fail` of a full audit (one without `CHECKS=`) before any later run of the same inputs.**

The family is judged from all recorded runs (`scripts/audit_family.py`), not from the newest one
alone. The runs compared are those with the inputs and audited commit of the newest finished run.
A recorded failure is not removed by a later pass.

### Pack

On the workstation, whose run left all three jobs away:

```bash
make audit-pack RUN=<workstation run directory> OUT=<new directory>
```

One package serves both servers.

### Get the operator's yes

Before **each** start, write down:

- the reason for the start;
- the server type;
- the maximum hours;
- the maximum price;
- what each outcome will mean (see below).

The operator approves each start. The lab limits price and hours for one server, not for the sum of
several.

Choose the server from a measured peak of memory plus headroom. A home test of about 10 minutes,
without swap, shows a job's process count and how its memory grows.

The hours and prices of the `openai-bsd` round are [below](#what-the-openai-bsd-round-took).

**Spot or regular price.** AWS can take a spot server back with two minutes' warning, and the disks go
with it. For one job of two hours or more, compare the regular price with the cost of losing the job.
Ask in the same question what happens if a spot server cannot start or is taken back.

## The start

The plan for `openai-bsd`, one server after the other, in either order:

| Server | Jobs |
| ------ | ---- |
| `r8a.12xlarge` | C9 and C15 side by side, then `Frob` |
| `r8i.12xlarge` | `Frob` |

`Frob` means the module `OAI.NumberTheory.BSD.RADCOM.ST.Frob`.

Check before the first job:

- The package and the checkout are on the server, on the work volume at `/scratch`. `/var/tmp` is on
  the 50 GB system disk. Copy over 16 to 24 separate connections (`-o ControlMaster=no
  -o ControlPath=none`): one connection is slow, and 8 gave about 5.5 MB/s. Compress the package first
  (`zstd`, in about 20 parts): 18 GB became 5.1 GB, and the upload took 12 minutes over 20 connections.
  Check the parts' hashes on the server before unpacking.
- The lab image was built after the last change to `audits/host.json` and `audits/tools.json`.
- The result disk has room. `make audit-away` refuses to start when `OUT` has less free space than
  the job output could need.
- The host note exists. On a rented server `HOST_NOTE` is a JSON file with exactly these text
  fields: `provider`, `instance_type`, `region`, `zone`, `image_id`. It goes into the public record.

## During

On `r8a.12xlarge`:

```bash
make audit-away PACKAGE=<directory> HOST_NOTE=<file> ONLY=C9,C15 TOGETHER=1 OUT=<directory>
make audit-away PACKAGE=<directory> HOST_NOTE=<file> ONLY=OAI.NumberTheory.BSD.RADCOM.ST.Frob OUT=<directory>
```

On `r8i.12xlarge`, the second command only.

`make audit-away` checks every file of the package before it starts anything. Without `OUT`, the
results go to `<package>-results` beside the package. Each job has its own result directory, so a
lost server costs only the job that was running.

**Copy each finished job's result home and verify it before the next job starts.** Recording it is
the verification: it is refused unless the directory holds exactly the files its `result.json`
lists, with those hashes.

When the last job's result is home and verified, **shut the server down at once** and check in the
provider's console that it and its disks are gone. Do the same when the approved hours or price run
out, or when a job ends in a way that needs thought: think with the server off.

**On a second start, name the jobs that are missing with `ONLY=`.** Without it `make audit-away` runs
every job of the package again, finished ones too, and a finished job costs money. A job that was
running when the server or the runner died has a result that says `started, not finished`: it is an
`error`, and it can be recorded like any other.

When only the runner dies and the server stays up, the checker goes on alone and keeps its memory,
until its time limit. Stop it before the second start:

```bash
systemctl --user list-units 'math-proofs-audit-away-*'
systemctl --user stop 'math-proofs-audit-away-*'
```

**Run the jobs from a service on a home machine, not from a terminal or an agent's session.** It
uploads, starts each job as a user service on the server, copies the result home, records it, and only
then starts the next job. It stops at anything that is not a clean pass.

If a spot server is lost, restart it **once**, and only when the approved hours and cost still cover
the whole lost phase and the upload. Otherwise ask the operator again.

## After

At home, for each result:

```bash
make audit-record FAMILY=openai-bsd RESULTS=<result directory, or the whole OUT>
```

One refused result does not stop the others from being recorded, but the command then fails.
Commit and merge the records. Then publish the site from `origin/master`:

```bash
make audit-site
```

- A pull request that **changes** an existing file under `docs/audits/<family>/away/` is a warning
  sign. Records are only added.
- `make audit-record FAMILY=<family> REJUDGE=<recorded result>` judges a stored result again and
  adds a new numbered judgment. It runs no job.
- `audits/rejudge-reasons.json` and `audits/void-results.json` can lift a recorded `fail`. They
  change by pull request only, and the operator's review is the approval.
- `make audit-prune` keeps the newest recorded run of each family and every newer one, or the newest
  three when none is recorded. It also keeps older `away`, `fail` and unfinished runs that are not
  recorded.

## What the `openai-bsd` round took

Run on 2026-12-30 in `ca-central-1a`. All jobs passed.

| Server | Price | Jobs | Job time | Peak memory | Server time | Cost |
| ------ | ----- | ---- | -------- | ----------- | ----------- | ---- |
| `r8i.12xlarge` | spot, 1.30 USD/h | `Frob` | 2 h 17 min | 267.6 GiB | 2.55 h | 3.31 USD |
| `r8a.16xlarge` | spot, 2.04 USD/h | C9 and C15 side by side | 1 h 18 min | 144.6 GiB each | 2.23 h | 4.56 USD |
| `r8a.12xlarge` | regular, 4.27 USD/h | `Frob` | 1 h 47 min | 267.5 GiB | 2.08 h | 8.87 USD |

The costs, 16.74 USD together, are server time times the hourly price, not the bill. Loading the disk
from the image (under 1 USD a start) and data transfer are extra.

- Spot `r8a.12xlarge` had no capacity in `ca-central-1a` or `1b`, so C9 and C15 ran on spot
  `r8a.16xlarge`. AWS took that server back 38 minutes into `Frob` ("no Spot capacity available").
  C9 and C15 were already home and recorded, so only `Frob` ran again, at the regular price.
- A new server gets a new result folder at home. The host note of the lost server names another
  instance type.
- Two `Frob` results never have the same `stdout`: lean4lean prints the time of the one long
  theorem. Compare the rest of the lines.

## What each outcome means

A job of `make audit-away`:

| Status | Meaning | What to do |
| ------ | ------- | ---------- |
| `pass` | The checker accepted. | Copy it home and record it. |
| `fail` | The checker rejected. | Record it. It stays in the public record. A later pass does not replace it. |
| `error` | No judgment: for example out of memory, timed out, or the runner failed. | Read the reason in `result.json`. Record it, then decide. |

- The status in `result.json` is provisional. `make audit-record` judges again from the files. It
  can turn a `pass` into an `error`, and never raises a verdict.
- A job that ends with exit status 125 is one whose checker never started: the shell around it could
  not write its start mark. It is an `error`.

The commands themselves (`make` prints the script's exit code as `Error <n>`):

| Command | Exit codes of the script |
| ------- | ------------------------ |
| `make audit` | 0 pass; 1 fail, or a run limited by `CHECKS=`; 2 invalid input or usage; 3 error; 4 away |
| `make audit-away` | 0 every job passed; 1 a job did not; 2 refused, nothing started |
| `make audit-pack` | 0 packed; 1 refused; 3 a file system error |
| `make audit-record RESULTS=` | 0 all recorded; 1 something was refused |

## Fixing the tool after a paid job

- Test the fix on Beal, Euclid and Fibonacci, which are free. **A tool fix never re-runs a paid job.**
- Any other paid run of a job needs a changed job hash, or a flaw that the kept result cannot
  settle. It also needs the operator's yes to its reason and price.
- A stored result counts for a home run that has the same job hash. So a fix that leaves the job
  lists unchanged keeps the paid results. A changed job hash means that job has to run again.
