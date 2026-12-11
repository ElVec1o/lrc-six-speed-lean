# sf2lean6.py (lane C, v10, 2026-12-10): per-top-node SWAR width Sf (static bound), thin glue.
# usage: python3 -I sf2lean6.py TOPFILE OUTDIR   -> OUTDIR/Sf.lean
# Same bound as cert2lean6 v10 swar_s, with the lvlTop constants of top2lean6.nf:
#   N <= sum |adjT coef| K_i K_j (K = box), dist(.,D) <= D/2, uS(s) <= (min(|s|max, 2^39)+1023)/1024;
#   S = bitlen(max test value) + 1. Unknown nodes fall back to the maximum (still a valid width if bndT accepts it).
import sys
top, out = sys.argv[1:3]
P60 = 1 << 60
rows = []
for line in open(top):
    if not line.startswith("NODE"): continue
    parts = [p.split() for p in line.strip().split("|")]
    h1 = [int(x) for x in parts[0][1:]]; m = int(parts[1][0])
    D = int(parts[5][1]); A = [int(x) for x in parts[6][1:]]; A = [A[m*i:m*i+m] for i in range(m)]
    bl = [int(x) for x in parts[8][2:]]; balls = [(bl[6*i:6*i+5], bl[6*i+5]) for i in range(int(parts[8][1]))]
    box = [int(x) for x in parts[9][1:]]
    K = [abs(x) for x in box[:m]]
    N = sum(abs(A[i][j] if i == j else 2*A[i][j]) * K[i] * K[j] for i in range(m) for j in range(i, m))
    r = max(rr for _, rr in balls)
    rE, tell, tr, dd, SD, p3, Dm = 4*81*r*r, 525*D*P60, 3*D*D, D*D, 37*D*P60, 27*D, 1
    a = D // 2
    v = [1, tell, rE*N + 1, 4*Dm*N, tr, N*Dm + a*a, dd]
    for t, rr in balls:
        s = sum(abs(x)*k for x, k in zip(t, K)); u = (min(s, 1 << 39) + 1023) // 1024
        v += [SD + p3*u*u, 27*rr*rr*N + 1]
    rows.append((h1, max(v).bit_length() + 2))
smax = max(s for _, s in rows)
L = lambda v: "[" + ", ".join(str(x) for x in v) + "]"
with open(out + "/Sf.lean", "w") as f:
    f.write("import LRSpectrumFull.Sext6.Gen6.Top6\n\nnamespace Gen6.Top\n\nset_option maxRecDepth 100000\n\n")
    f.write("/-- per-top-node SWAR width minus 1 (static bound, sf2lean6 v11), keyed by h1 -/\n")
    f.write("def sfTab : List (List Int × Nat) := [\n  " + ",\n  ".join("(%s, %d)" % (L(h), s) for h, s in rows) + "]\n\n")
    f.write("def Sf (T : TNode) : Nat := ((List.lookup T.h1 sfTab).getD %d)\n\nend Gen6.Top\n" % smax)
print("nodes", len(rows), "S range", min(s for _, s in rows), smax, file=sys.stderr)
