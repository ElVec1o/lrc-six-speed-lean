#!/usr/bin/env python3
"""Split a big six-speed assembly module Shards/R<id>A.lean into sub-assemblies (2026-12-11).

  R<id>A_<j>.lean : the chunk theorems c<i> of block j (verbatim from the original) and
                    kb<j> := k_a ++ (... ++ k_z),  cb<j> : chunkOKF hdr cs a kb<j> = true
                    (same chunkOKF_append chain as the original, restricted to the block).
  R<id>A.lean     : slices s0.. (verbatim), kidsAll := kb0 ++ (kb1 ++ ...), chunks (block chain),
                    rep_ok and done0 with the original statements.
The original is kept as R<id>A.lean.orig and is always the input (idempotent).
usage: gen_split.py BLOCK RID [RID ...]     prints one drive6c plan line per rep on stdout
"""
import os, re, sys, shutil, subprocess

SH = "/Users/vico/Documents/elvec1o/LRC/programme/lean-mathlib/LRSpectrumFull/Sext6/Gen6/Shards"
PFX = "LRSpectrumFull.Sext6.Gen6.Shards."


def chain(ids, kname, cname):
    """right-nested chunkOKF_append chain, original text form; ids are start indices."""
    if len(ids) == 1:
        return cname(ids[0])
    # build from the tail: acc = proof for ids[j:], lst = list term for ids[j:]
    acc = cname(ids[-1]); lst = "(%s)" % kname(ids[-1])
    for j in range(len(ids) - 2, -1, -1):
        a, b = ids[j], ids[j + 1]
        acc = "(chunkOKF_append hdr cs %d %s %s %s ((show %d + %s.length = %d from rfl) ▸ %s))" % (
            a, kname(a), lst, cname(a), a, kname(a), b, acc)
        lst = "(%s ++ %s)" % (kname(a), lst)
    return acc


def nest(names):
    s = names[-1]
    for n in reversed(names[:-1]):
        s = "%s ++ (%s)" % (n, s)
    return s


def split(rid, B):
    a_path = "%s/%sA.lean" % (SH, rid); orig = a_path + ".orig"
    if not os.path.exists(orig):
        shutil.copy2(a_path, orig)
    lines = open(orig).read().split("\n")
    head = [l for l in lines[:200] if l.startswith("import ") and not l.startswith("import " + PFX)]
    ns_i = next(i for i, l in enumerate(lines) if l.startswith("namespace "))
    pre = lines[ns_i:next(i for i, l in enumerate(lines) if l.startswith("theorem s0 "))]  # namespace/open/set_option
    ns = lines[ns_i].split()[1]
    c_start = next(i for i, l in enumerate(lines) if re.match(r"theorem c\d+ ", l))
    k_i = next(i for i, l in enumerate(lines) if l.startswith("noncomputable def kidsAll"))
    sblock = lines[next(i for i, l in enumerate(lines) if l.startswith("theorem s0 ")):c_start]
    # chunk theorems: blocks starting at "theorem c<i> "
    cth = {}; cur = None
    for l in lines[c_start:k_i]:
        m = re.match(r"theorem c(\d+) ", l)
        if m: cur = int(m.group(1)); cth[cur] = [l]
        elif cur is not None and l.strip(): cth[cur].append(l)
    order = [int(x) for x in re.findall(r"\bk(\d+)\b", lines[k_i].split(":=", 1)[1])]
    assert order == sorted(order) and set(order) == set(cth), rid
    assert re.search(r"theorem rep_ok : checkRep6F hdr cs kidsAll = true", "\n".join(lines[k_i:]))
    tail = lines[next(i for i, l in enumerate(lines) if l.startswith("theorem rep_ok")):]
    # name -> W module
    owner = {}
    out = subprocess.run("grep -oE '^(noncomputable def|theorem|def) [A-Za-z0-9_]+' %s/%sW*.lean %s/%sH.lean"
                         % (SH, rid, SH, rid), shell=True, capture_output=True, text=True).stdout
    for l in out.splitlines():
        f, d = l.split(":", 1)
        owner[d.split()[-1]] = os.path.basename(f)[:-5]
    def mods_for(text):
        return sorted({owner[n] for n in re.findall(r"\b([A-Za-z_][A-Za-z0-9_]*)\b", text) if n in owner})
    blocks = [order[i:i + B] for i in range(0, len(order), B)]
    subs = []
    for j, blk in enumerate(blocks):
        body = "\n\n".join("\n".join(cth[i]) for i in blk)
        imps = head + ["import " + PFX + m for m in mods_for(body)]
        txt = "\n".join(imps) + "\n\n" + "\n".join(pre) + "\n" + body + "\n\n"
        txt += "noncomputable def kb%d : List Child6 := %s\n\n" % (j, nest(["k%d" % i for i in blk]))
        txt += "theorem cb%d : chunkOKF hdr cs %d kb%d = true := %s\n\n" % (
            j, blk[0], j, chain(blk, lambda i: "k%d" % i, lambda i: "c%d" % i))
        txt += "end %s\n" % ns
        open("%s/%sA_%d.lean" % (SH, rid, j), "w").write(txt)
        subs.append("%sA_%d" % (rid, j))
    starts = [b[0] for b in blocks]
    sb = "\n".join(sblock)
    imps = head + ["import " + PFX + s for s in subs] + ["import " + PFX + m for m in mods_for(sb + "\n".join(tail)) if not m.endswith("H")] \
        + ["import " + PFX + rid + "H"]
    txt = "\n".join(imps) + "\n\n" + "\n".join(pre) + "\n" + sb.rstrip() + "\n\n"
    txt += "noncomputable def kidsAll : List Child6 := %s\n\n" % nest(["kb%d" % j for j in range(len(blocks))])
    bi = {s: j for j, s in enumerate(starts)}
    txt += "theorem chunks : chunkOKF hdr cs 0 kidsAll = true := %s\n\n" % chain(
        starts, lambda a: "kb%d" % bi[a], lambda a: "cb%d" % bi[a])
    txt += "\n".join(tail)
    open(a_path, "w").write(txt)
    return "%s %s Shards.%sA" % (rid, " ".join("Shards." + s for s in subs), rid)


if __name__ == "__main__":
    B = int(sys.argv[1])
    for rid in sys.argv[2:]:
        print(split(rid, B), flush=True)
