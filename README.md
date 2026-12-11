# Six-speed lonely runner classification (ML < 1/6) in Lean 4

2026-12-12. Author: Vico Bonfioli. Licence: CC-BY-4.0 (`LICENSE.md`). Not peer reviewed.
**Status: full from-scratch kernel rebuild on GitHub Actions pending.** The proof compiled end to end on the development machine (standard axioms only); the public rebuild result and the paper will be added here when available.

## What is proved

`thm_1_10_uncond` (`lean/LRSpectrumFull/Sext6/Gen6/Main.lean`):

    theorem thm_1_10_uncond (v : Fin 6 → ℤ) (hpos : ∀ i, 0 < v i) (hinj : Function.Injective v)
        (hprim : Sext6.Primitive v) : ML v < 1 / 6 ↔ Gen6.Fidelity.Thm110List v

A primitive set of six distinct positive integers has maximum loneliness `ML < 1/6` iff it is a reordering of
(a) `{1,2,3,4,5,6s}`, (b) `{1,3,4,5,9,6s}` (`s ≥ 1`), (c) `{|A|,|B|,|A+B|,|2A+B|,|3A+B|,|3A+2B|}` for coprime `A,B`
with all entries nonzero and 6 dividing none of `A-B, 2A-B, A-2B, A-3B, 2A-3B, A-4B`, or (d) one of nine sporadic sets.
This is Theorem 1.10 (classification part) of Yi–Gill–Kim–Bu, arXiv:2610.40694v3, and the list part of Cordella's
Conjecture 6.2 (arXiv:2609.03444). `ML` is `LRSpectrumFull/MaxLoneliness.lean` (`sSup` of the gap over `t : ℝ`).
The non-primitive form is `gen6_final_uncond`. Axioms of both: `propext`, `Classical.choice`, `Quot.sound` only
(no `sorry`, no `native_decide`); log of the development-tree run in `build-record/` (to be added at release).

**Not proved here:** the statement on the values (all values below 1/6 are `(P-1)/(6P)`, `P ≥ 7`, `gcd(P,6)=1`);
the Stage I value formulas on the three families are Lean theorems (`Sext6/Stage1/`), the corollary is not assembled.
The Rust producer and the converters are untrusted (only the kernel's verdict on the hashed Lean files counts).

## Status

| Item | State |
|---|---|
| Kernel check in the development tree (2026-12-10/11) | done; 15,592 modules in the closure; 63.3 CPU-h for the 15,438 certificate units |
| Clean rebuild in this repository (CI) | **not run yet**; workflow and scripts are written, plan generated locally, pilot pending |
| Byte-level regeneration of the shard files from the certificate files | **not claimed** (see `docs/PROVENANCE.md`) |

## Layout

| Path | Content |
|---|---|
| `lean/` | `lakefile.toml`, `lean-toolchain` (Lean 4.30.0), `lake-manifest.json` (Mathlib `c5ea0035…`, tag v4.30.0), and the 668 source files of the closure that are in git (theory, Gen5/Gen6 soundness, Stage I, top tree `TopData/`, group modules `Shards/G00..G13`, `Shards/Checked`, `Main`, `Controls6`) |
| `data/bundle.sha256`, `data/git_files.sha256` | SHA-256 of all 14,925 shard files (release asset `sixspeed-shards-v1.tar.zst`, 660 MB raw) and of the 668 git files |
| `data/modules_in_git.txt`, `modules_in_bundle.txt`, `closure_modules.txt` | module lists |
| `data/times.tsv` | measured cpu/wall/RSS of each of the 15,438 units (local run) |
| `data/plan_reference/` | reference chunk plans (summary and JSON) |
| `data/certs.sha256` | hashes of the 4,122 raw certificate files (202 MB; optional second bundle, provenance only) |
| `gen/ygb_gen6/` | the untrusted producer and converters (Rust `ygb_gen6`, `cert2lean6_v9.rs`, `top2lean6.py`, `seal2lean6.py`, `gen_split.py`) |
| `scripts/ci/`, `.github/workflows/sixspeed-kernel-check.yml` | CI (see `docs/CI.md`) |
| `scripts/local/` | import-closure and graph tools used to cut this repository |

## How to verify

1. Hashes (needs the bundle unpacked into `lean/`): `scripts/verify_hashes.sh all`.
2. From-scratch kernel rebuild: GitHub Actions, workflow *sixspeed-kernel-check*, run by hand: mode `pilot` first (one chunk job, calibrates runner speed),
   then mode `full`. The last job must end with `FINAL PASS` and an `axioms.txt` with the three standard axioms for `thm_1_10_uncond`, `gen6_final_uncond`, `Gen6.checked6`.
3. Locally: do **not** run `lake build` on the tree (15,000 modules, one lean worker per core, up to several GB each).
   Compile modules one at a time with `scripts/ci/build_list.sh` and the lists produced by `scripts/ci/plan.py`.

Cost (measured on the development machine): units 63.3 CPU-h; one process importing the whole closure peaks at about 5 GB; the largest unit module peaks at 3.7 GB.

## Credits

Francesco Cordella proposed this target and made the problem precise (arXiv:2609.03444); H. Yi, K. Gill, R. Kim and B. Bu proved the classification
on paper with computer assistance (arXiv:2610.40694v3, §14) using the search method of the author's five-speed work
(github.com/ElVec1o/lonely-runner-five-speed, DOI 10.5281/zenodo.24443755).

## AI disclosure

Lean sources, Rust code, scripts and drafts were produced by Claude models (Anthropic) as agents under the author's direction. The Lean kernel is the referee of the proof.
