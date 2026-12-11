# CI design (from-scratch kernel rebuild)

Modelled on `rifford-n6` (`n6-kernel-check.yml`). Trigger: by hand only.

| Job | Runs | Content | Estimate |
|---|---|---|---|
| base | 1 | toolchain only; fetch shard bundle; `verify_hashes.sh`; `plan.py`; compile 7 core modules + H of the 10 heavy reps | < 30 min [CHECK] |
| theory | 1 | `lake exe cache get`; 130 Mathlib-dependent modules sequentially | not measured [CHECK] |
| s1 | 32 (default plan: lanes=2, cap=3600) | 15,000+ units, `lean -o`, hash-pinned, ledger | 1.6 h each at an assumed 1.6x slowdown vs the local cpu time; <= 20 at once |
| s2 | 1 | assemblies (A_j, A) of the 10 heavy reps; downloads 21 stage-1 artifacts by name | 0.3 h |
| final | 1 | unpack all oleans (about 5.2 GB), ledger audit, 17 assembly modules (TopData.All, G00..G13, Checked, Main), controls, axioms | about 15 min of Lean + unpack/hash time; one process peaks at ~5 GB |

Planned totals: 63.3 cpu-h of units, about 50 runner-hours in stage 1, wall time about 5 to 6 h (two waves of at most 20 jobs).
Reference plans: `data/plan_reference/` (lanes 2 / cap 7200: 16 jobs of ~3.1 h; lanes 2 / cap 3600: 32 jobs of ~1.6 h; lanes 4 / cap 3600: 17 jobs, needs 16 GB RAM).

Memory rule: units with measured peak RSS above 2,800 MB (12 top-tree chains) run in 1-lane jobs; all others at most 2,621 MB, so 2 lanes need under 6 GB.
Disk: oleans of all units are 5.2 GB (development tree, `.olean` only), Mathlib cache about the same; `setup.sh` frees the preinstalled toolchains and adds 8 GB swap.

Gates: every source is compared with `data/*.sha256` before compilation (job) and again in `final.sh`; every olean is hashed in the job and re-hashed in `final.sh`;
the ledger of the run must contain each module once, all with this run id; modules whose log mentions `error` or `sorry` fail the job; no retries (a failed job is reported, not repaired).
Axioms are printed from a separate non-`module` importer file. No closure file is in `module` form (`verify_hashes.sh` enforces it), so the N6 lesson (private oleans deleted by chunk jobs) does not apply.

Untested parts (written, not run): the whole workflow YAML, `final.sh`, `get_needs.sh`, `fetch_bundle.sh` (needs a release), `theory.sh`, control C2.
Tested locally: `plan.py` (three parameter sets), control C1 (one `lean` run on a mutated rep-0 header: rejected), YAML syntax.
