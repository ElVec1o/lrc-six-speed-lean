#!/usr/bin/env python3
"""Chunk plan for the from-scratch kernel rebuild of the six-speed certificate (thin glue, runs in seconds).

usage: plan.py LEANDIR TIMES OUTDIR [lanes=2] [cap=7200] [heavy=3000] [slow=1.6] [memcut=2800]

LEANDIR  the `lean/` directory with ALL sources of the closure present (git files + unpacked shard bundle)
TIMES    data/times.tsv   "module <TAB> cpu_s <TAB> wall_s <TAB> rss_mb" measured in the 2026-12-11 local run
OUTDIR   receives base.txt theory.txt asm.txt s1/jobK.tsv s2/jobK.tsv s1.json s2.json summary.txt

Module classes (computed from the import graph of LRSpectrumFull.Sext6.Gen6.Main, nothing is hard-coded):
  unit    Gen6.Shards.R<id>{H,W<k>,A,A_<j>} and Gen6.TopData.N<k>*   (core-only, no Mathlib, built with plain `lean -o`)
  core    modules imported by units that are not units (7 modules, core-only)         -> base job
  asm     everything that imports a unit (G00..G13, Checked, TopData.All, Main)        -> final job
  theory  the remaining ~130 modules (need Mathlib)                                    -> theory job
Reps whose measured cpu exceeds `heavy` seconds are split: H goes to the base job, the W<k> are packed into
stage-1 atoms of at most `heavy`*0.8 s, and the assembly part (A_<j>, A) becomes a stage-2 atom that needs those jobs.
Lanes: `lanes` lean processes per job (2); atoms whose measured peak RSS exceeds `memcut` MB go to 1-lane jobs.
Job wall estimate = (cpu of the busiest lane) * slow, slow = assumed runner/measurement-machine speed ratio [CHECK].
"""
import re, os, sys, json, math, collections

leandir, timesf, outdir = sys.argv[1:4]
kw = dict(a.split('=') for a in sys.argv[4:])
LANES = int(kw.get('lanes', 2)); CAP = float(kw.get('cap', 7200)); HEAVY = float(kw.get('heavy', 3000))
SLOW = float(kw.get('slow', 1.6)); MEMCUT = int(kw.get('memcut', 2800))
ROOT = 'LRSpectrumFull.Sext6.Gen6.Main'
ROOT2 = 'LRSpectrumFull.Sext6.Gen6.Cor62.Cor62Final'   # Conjecture 6.2 corollary, added 2026-12-12; imports Main, so it is an asm module
P = 'LRSpectrumFull.Sext6.Gen6.'


def imports(path):
    s = open(path, encoding='utf8').read(); out = []; i = 0
    while True:
        i += re.match(r'\s*', s[i:]).end()
        if s.startswith('--', i):
            j = s.find('\n', i); i = len(s) if j < 0 else j; continue
        if s.startswith('/-', i): i = s.find('-/', i) + 2; continue
        m = re.match(r'(?:public\s+)?import\s+(\S+)', s[i:])
        if m: out.append(m.group(1)); i += m.end(); continue
        break
    return out

G = {}; ext = set(); st = [ROOT, ROOT2]
while st:
    m = st.pop()
    if m in G: continue
    if not m.startswith('LRSpectrumFull'): ext.add(m); continue
    G[m] = imports(os.path.join(leandir, m.replace('.', '/') + '.lean')); st += G[m]

def unit(m): return bool(re.match(re.escape(P) + r'(Shards\.R\d{5}|TopData\.N\d)', m))
def gid(m):
    r = re.match(re.escape(P) + r'Shards\.R(\d{5})', m)
    if r: return 'R' + r.group(1)
    return 'T' + re.match(re.escape(P) + r'TopData\.N(\d+)', m).group(1)

core = set(); st = [m for m in G if unit(m)]
while st:
    m = st.pop()
    for d in G[m]:
        if d in G and not unit(d) and d not in core: core.add(d); st.append(d)
def ext_of(ms):
    e = set(); seen = set(); st = list(ms)
    while st:
        m = st.pop()
        if m in seen: continue
        seen.add(m)
        for d in G[m]:
            if d in G: st.append(d)
            else: e.add(d)
    return e
assert not ext_of(core | {m for m in G if unit(m)}), "units/core import something outside LRSpectrumFull"
dep = {}
def dunit(m):
    if m in dep: return dep[m]
    dep[m] = False
    dep[m] = any(unit(d) or (d in G and dunit(d)) for d in G[m] if d in G); return dep[m]
asm = sorted(m for m in G if not unit(m) and dunit(m))
theory = sorted(m for m in G if not unit(m) and m not in core and not dunit(m))

times = {}
for l in open(timesf):
    t = l.rstrip('\n').split('\t'); times[t[0]] = (float(t[1]), float(t[2]), int(t[3]))
units = [m for m in G if unit(m)]
missing = [m for m in units if m not in times]; assert not missing, missing[:3]

def topo(ms):
    s = set(ms); out = []; seen = set()
    def v(m):
        if m in seen: return
        seen.add(m)
        for d in sorted(G[m]):
            if d in s: v(d)
        out.append(m)
    for m in sorted(ms): v(m)
    return out

def cost(ms): return sum(times[m][0] for m in ms)
def rss(ms): return max(times[m][2] for m in ms)

grp = collections.defaultdict(list)
for m in units: grp[gid(m)].append(m)
base_extra = []            # H modules of heavy reps
s1 = []                    # atoms (name, modules, cost, rss)
s2 = []                    # atoms (name, modules, cost, rss, needs=[s1 atom names])
for g, ms in sorted(grp.items()):
    c = cost(ms)
    if g[0] == 'R' and c > HEAVY:
        H = [m for m in ms if re.search(r'R\d{5}H$', m)]
        W = sorted([m for m in ms if re.search(r'R\d{5}W\d+$', m)])
        A = [m for m in ms if m not in H and m not in W]
        base_extra += H
        cur = []; k = 0
        for m in W:
            if cur and cost(cur) + times[m][0] > 0.8 * HEAVY:
                s1.append(('%sw%d' % (g, k), cur, cost(cur), rss(cur))); cur = []; k += 1
            cur.append(m)
        if cur: s1.append(('%sw%d' % (g, k), cur, cost(cur), rss(cur)))
        s2.append((g + 'a', topo(A), cost(A), rss(A), [a[0] for a in s1 if a[0].startswith(g + 'w')]))
    else:
        s1.append((g, topo(ms), c, rss(ms)))

def pack(atoms, lanes, tag):
    """LPT onto J*lanes lanes; returns list of jobs, each a list of lanes, each a list of atoms."""
    if not atoms: return []
    tot = sum(a[2] for a in atoms); J = max(1, math.ceil(tot / (lanes * CAP)))
    ln = [[0.0, []] for _ in range(J * lanes)]
    for a in sorted(atoms, key=lambda a: -a[2]):
        x = min(ln, key=lambda l: l[0]); x[0] += a[2]; x[1].append(a)
    return [[ln[j * lanes + i][1] for i in range(lanes)] for j in range(J)]

def emit(stage, atoms, lanes_of):
    jobs = []
    for lanes, sel in lanes_of:
        jobs += [(lanes, j) for j in pack(sel, lanes, stage)]
    os.makedirs(os.path.join(outdir, stage), exist_ok=True)
    meta = []
    for k, (lanes, job) in enumerate(jobs):
        needs = sorted({n for ln in job for a in ln for n in (a[4] if len(a) > 4 else [])})
        with open(os.path.join(outdir, stage, 'job%d.tsv' % k), 'w') as f:
            for li, ln in enumerate(job):
                for a in ln:
                    for m in a[1]: f.write('%d\t%s\n' % (li, m))
        lc = [sum(a[2] for a in ln) for ln in job]
        meta.append(dict(id=k, lanes=lanes, atoms=[a[0] for ln in job for a in ln], needs=needs,
                         cpu_s=round(sum(lc)), busiest_lane_s=round(max(lc)), eta_h=round(max(lc) * SLOW / 3600, 2),
                         peak_rss_mb=max((a[3] for ln in job for a in ln), default=0)))
    return meta

big = [a for a in s1 if a[3] > MEMCUT]; small = [a for a in s1 if a[3] <= MEMCUT]
m1 = emit('s1', s1, [(LANES, small), (1, big)])
atom_job = {}
for j in m1:
    for a in j['atoms']: atom_job[a] = j['id']
big2 = [a for a in s2 if a[3] > MEMCUT]; small2 = [a for a in s2 if a[3] <= MEMCUT]
m2 = emit('s2', s2, [(LANES, small2), (1, big2)])
for j in m2: j['needs_jobs'] = sorted({atom_job[n] for n in j['needs']})

# every unit exactly once
cov = collections.Counter()
for stage, meta in (('s1', m1), ('s2', m2)):
    for j in meta:
        for l in open(os.path.join(outdir, stage, 'job%d.tsv' % j['id'])): cov[l.split('\t')[1].strip()] += 1
assert set(cov) | set(base_extra) == set(units) and all(v == 1 for v in cov.values()) \
    and not (set(cov) & set(base_extra)), 'coverage'

def w(name, lines):
    with open(os.path.join(outdir, name), 'w') as f: f.write(''.join(l + '\n' for l in lines))
w('base.txt', topo(core) + topo(base_extra))
w('theory.txt', topo(theory)); w('asm.txt', topo(asm))
json.dump([j['id'] for j in m1], open(os.path.join(outdir, 's1.json'), 'w'))
json.dump([j['id'] for j in m2], open(os.path.join(outdir, 's2.json'), 'w'))
json.dump(dict(s1=m1, s2=m2), open(os.path.join(outdir, 'plan.json'), 'w'), indent=1)

tot = sum(times[m][0] for m in units)
L = ['units %d  (reps %d, top nodes %d)  total measured cpu %.2f h' % (len(units), sum(1 for g in grp if g[0] == 'R'), sum(1 for g in grp if g[0] == 'T'), tot / 3600),
     'base: core %d + heavy-rep H %d modules; theory %d modules (Mathlib); asm %d modules; Mathlib imports of theory/asm: %d' % (len(core), len(base_extra), len(theory), len(asm), len(ext_of(theory + asm) if True else [])),
     'heavy reps (cpu > %.0f s): %s' % (HEAVY, ', '.join(sorted({a[0][:6] for a in s2}))),
     'stage 1: %d jobs (%d x %d-lane, %d x 1-lane); stage 2: %d jobs' % (len(m1), sum(1 for j in m1 if j['lanes'] > 1), LANES, sum(1 for j in m1 if j['lanes'] == 1), len(m2)),
     'stage 1 job ETA (busiest lane cpu x %.1f): max %.2f h, mean %.2f h, sum of lane-cpu %.2f h' % (SLOW, max(j['eta_h'] for j in m1), sum(j['eta_h'] for j in m1) / len(m1), sum(j['cpu_s'] for j in m1) / 3600)]
if m2: L.append('stage 2 job ETA: max %.2f h, jobs %s' % (max(j['eta_h'] for j in m2), [(j['id'], j['eta_h'], j['needs_jobs']) for j in m2]))
L.append('max single-module measured peak RSS in units: %d MB' % max(times[m][2] for m in units))
w('summary.txt', L); print('\n'.join(L))
