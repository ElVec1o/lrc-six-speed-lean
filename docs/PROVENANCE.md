# Provenance of the generated Lean modules

* Certificate files (raw, untrusted): `gen6_certdir/R00000..R04121.txt` (202 MB; hashes in `data/certs.sha256`), written by the Rust producer `gen/ygb_gen6` (`ygb_gen6_v1`), plus `gen6_top.txt` (top tree, 8 MB).
* `cert2lean6` (version 9, `gen/ygb_gen6/src/bin/cert2lean6_v9.rs`) writes `R<id>H`, `R<id>W<k>`, `R<id>A`. Of the 14,925 shard files in the closure, 14,532 are byte-identical to the output kept from that run
  (`INVENTION_2026_12/SIX_SPEED_LEAN/shards_v9`); the other 393 are the 56 assemblies re-split by `gen_split.py` (56 changed `R<id>A` plus 337 new `R<id>A_<j>`).
* Re-running version 9 on rep 3 reproduces `R00003H` byte for byte but not the packing of `R00003W*` for the command-line parameters tried (`MAXCOST 150000`, several second parameters);
  the exact parameters of the original run were not recorded. Hence: the shard files of record are the hashed files in the bundle; regeneration is not claimed.
* `TopData/` is produced by `top2lean6.py` from the top-tree data; `Shards/G*.lean` and `Shards/Checked.lean` by `seal2lean6.py`. Both are in git and hashed.
