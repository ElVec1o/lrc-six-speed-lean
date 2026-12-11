# Lane C glue (2026-12-10): group modules and the root `checked6` over the per-rep seals `Gen6.C.Rxxxxx.done`.
# usage: seal2lean6.py OUTDIR groups            -> Shards/G00..G13.lean (one per repH chunk of TopData/RepH.lean), Shards/Checked.lean
#        seal2lean6.py OUTDIR pilot NAME i,j,..  -> Shards/NAME.lean: the seals of the listed reps over their literal pairs
# EXTRA_MOD (env) = module defining Gen6.kidExtra6 (default lane B CheckX6; switch to the core-only file when it exists).
import sys, re, os
out, mode = sys.argv[1], sys.argv[2]
XM = os.environ.get("EXTRA_MOD")   # unset: seals without side checks (RepDoneF0)
PRED = "RepDoneF kidExtra6" if XM else "RepDoneF0"
DONE = "done" if XM else "done0"
HDR0 = "set_option maxRecDepth 100000\nset_option maxHeartbeats 0\nset_option Elab.async false\n\nnamespace Gen6\n\n"

HDR = HDR0.replace("namespace Gen6\n", "namespace Gen6\nopen Gen6.FastC\n")
def chain(ids):
    t = "doneF_nil"
    for i in reversed(ids):
        t = "(doneF_cons C.R%05d.%s\n    %s)" % (i, DONE, t)
    return t

def imports(ids):
    return "".join("import LRSpectrumFull.Sext6.Gen6.Shards.R%05dA\n" % i for i in ids)

rh = open(os.path.join(out, "..", "TopData", "RepH.lean")).read()
chunks = [len(re.findall(r"\(\(\[", b)) for b in re.split(r"noncomputable def repH\d+ ", rh)[1:]]

if mode == "groups":
    a = 0
    for q, n in enumerate(chunks):
        ids = list(range(a, a + n)); a += n
        with open(os.path.join(out, "G%02d.lean" % q), "w") as f:
            f.write("import LRSpectrumFull.Sext6.Gen6.TopData.RepH\nimport LRSpectrumFull.Sext6.Gen6.SealedF\n" + imports(ids) + "\n" + HDR)
            f.write("theorem g%02d : ∀ p ∈ Top.repH%d, %s p :=\n  %s\n\nend Gen6\n" % (q, q, PRED, chain(ids)))
    acc = "g00"
    for q in range(1, len(chunks)):
        acc = "(doneF_append %s g%02d)" % (acc, q)
    with open(os.path.join(out, "Checked.lean"), "w") as f:
        f.write("import LRSpectrumFull.Sext6.Gen6.TopData.All\n" + "".join("import LRSpectrumFull.Sext6.Gen6.Shards.G%02d\n" % q for q in range(len(chunks))))
        f.write("\n" + HDR + "/-- the kernel side of the six-speed classification (interface `Checked6`, FableP/Sealed.lean) -/\n")
        if XM:
            f.write("theorem checked6F : Checked6F kidExtra6 :=\n  checked6F_of Top.repH Top.topFates Top.topFates_h1 Top.topFates_ok\n    %s\n\nend Gen6\n" % acc)
        else:
            f.write("theorem checked6F0 : Top.topFates.map Top.fateH1 = Top.h1Cands ∧ Top.topFates.all (Top.fateOK Top.repH) = true ∧\n    ∀ p ∈ Top.repH, RepDoneF0 p :=\n  ⟨Top.topFates_h1, Top.topFates_ok, %s⟩\n\nend Gen6\n" % acc)
    print("groups", len(chunks), "reps", a)
elif mode == "pilot":
    name, ids = sys.argv[3], [int(x) for x in sys.argv[4].split(",")]
    with open(os.path.join(out, name + ".lean"), "w") as f:
        f.write(imports(ids) + "\n" + HDR)
        f.write("theorem pilot : ∀ p ∈ [%s], %s p :=\n  %s\n\nend Gen6\n" % (", ".join("(C.R%05d.hdr.h1, C.R%05d.hdr.h2)" % (i, i) for i in ids), PRED, chain(ids)))
    print("pilot", name, len(ids))
