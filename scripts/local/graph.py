import re,os,sys,json
root='/Users/vico/Documents/elvec1o/LRC/programme/lean-mathlib'
def imports(p):
    s=open(p,encoding='utf8').read(); out=[]; i=0
    while True:
        i+=re.match(r'\s*',s[i:]).end()
        if s.startswith('--',i):
            j=s.find('\n',i); i=len(s) if j<0 else j; continue
        if s.startswith('/-',i): i=s.find('-/',i)+2; continue
        m=re.match(r'(?:public\s+)?import\s+(\S+)',s[i:])
        if m: out.append(m.group(1)); i+=m.end(); continue
        break
    return out
mods=[l.strip() for l in open('closure.txt')]
G={m:imports(os.path.join(root,m.replace('.','/')+'.lean')) for m in mods}
P='LRSpectrumFull.Sext6.Gen6.'
def unit(m):
    if m.startswith(P+'Shards.R'): return 'rep'
    if m.startswith(P+'TopData.N'): return 'top'
    return None
# memoised: does m depend (transitively) on a unit module
dep={}
def dunit(m):
    if m in dep: return dep[m]
    dep[m]=False
    r=any((unit(d) is not None) or (d in G and dunit(d)) for d in G.get(m,[]) if d.startswith('LRSpectrumFull'))
    dep[m]=r; return r
# core = modules needed by units (transitively), not units
core=set(); st=[m for m in mods if unit(m)]
while st:
    m=st.pop()
    for d in G[m]:
        if d in G and not unit(d) and d not in core: core.add(d); st.append(d)
asm=[m for m in mods if not unit(m) and dunit(m)]
theory=[m for m in mods if not unit(m) and not dunit(m) and m not in core]
print('units',sum(1 for m in mods if unit(m)),'core',len(core),'asm',len(asm),'theory',len(theory))
print('core:',sorted(core))
print('asm:',[m.replace(P,'') for m in asm][:40], len(asm))
json.dump({'core':sorted(core),'asm':sorted(asm),'theory':sorted(theory)},open('layers.json','w'),indent=0)
# ---- units
import collections
def gid(m):
    r=re.match(re.escape(P)+r'Shards\.R(\d{5})',m)
    if r: return 'R'+r.group(1)
    r=re.match(re.escape(P)+r'TopData\.N(\d+)',m)
    if r: return 'T'+r.group(1)
grp=collections.defaultdict(list)
for m in mods:
    if unit(m): grp[gid(m)].append(m)
cross=collections.Counter()
for g,ms in grp.items():
    for m in ms:
        for d in G[m]:
            if d in G and not unit(d)==None and gid(d)!=g: cross[(g,gid(d))]+=1
print('groups',len(grp),'cross-group edges',len(cross),list(cross)[:10])
# topological order inside group
def topo(ms):
    s=set(ms); out=[]; seen=set()
    def v(m):
        if m in seen: return
        seen.add(m)
        for d in G[m]:
            if d in s: v(d)
        out.append(m)
    for m in sorted(ms): v(m)
    return out
times={}
for l in open('done_all.txt'):
    t=l.split(); times[P+t[0]]=(float(t[1]),float(t[2]),int(t[3]) if len(t)==5 else 0)
miss=[m for m in mods if unit(m) and m not in times]
print('units without timing',len(miss),miss[:5])
out=[]
for g,ms in grp.items():
    o=topo(ms); cpu=sum(times.get(m,(0,0,0))[0] for m in o); rss=max(times.get(m,(0,0,0))[2] for m in o)
    out.append((g,cpu,rss,[m[len(P):] for m in o]))
json.dump(out,open('units.json','w'))
out.sort(key=lambda x:-x[1])
print('top units by cpu',[(g,round(c),r,len(o)) for g,c,r,o in out[:8]], 'sum cpu h',sum(x[1] for x in out)/3600)
