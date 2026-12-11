import sys,re
top,cert,out=sys.argv[1:4]
L=lambda v:"["+", ".join(str(x) for x in v)+"]"
LL=lambda m:"["+", ".join(L(r) for r in m)+"]"
reps=[]
import os
files=[os.path.join(cert,f) for f in sorted(os.listdir(cert)) if f.startswith("R")] if os.path.isdir(cert) else [cert]
for fn in [f for f in files]:
  for line in open(fn):
    if line.startswith("REP "):
        t=line.split(); h1=[int(x) for x in t[2].split(',')]; h2=[int(x) for x in t[4].split(',')]; reps.append((h1,h2))
with open(out+"/RepH.lean","w") as f:
    f.write("import LRSpectrumFull.Sext6.Gen6.Top6\n\nnamespace Gen6.Top\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n")
    CH=300; parts=[reps[a:a+CH] for a in range(0,len(reps),CH)]
    for q,pt in enumerate(parts):
        f.write("noncomputable def repH%d : List (List Int × List Int) := [\n"%q)
        f.write(",\n".join("  ((%s : List Int), (%s : List Int))"%(L(a),L(b)) for a,b in pt)); f.write("]\n\n")
    f.write("/-- (h1, h2) of the %d reps, in certificate order -/\nnoncomputable def repH : List (List Int × List Int) :=\n  %s\n\nend Gen6.Top\n"%(len(reps)," ++ ".join("repH%d"%q for q in range(len(parts)))))
fates=[]; cur=None
for line in open(top):
    t=line.split()
    if t[0]=="TOP": continue
    if t[0]=="H1S": fates.append(("s",[int(x) for x in t[1:7]]))
    elif t[0]=="H1NADM": fates.append(("n",[int(x) for x in t[1:7]]))
    elif t[0]=="NODE":
        parts=[p.split() for p in line.strip().split("|")]
        h1=[int(x) for x in parts[0][1:]]; m=int(parts[1][0])
        B=[int(x) for x in parts[2][1:]]; b=[B[6*i:6*i+6] for i in range(m)]
        e=[int(x) for x in parts[3][1:]]
        X=[int(x) for x in parts[4][1:]]; X=[X[m*x:m*x+m] for x in range(6)]
        D=int(parts[5][1]); A=[int(x) for x in parts[6][1:]]; A=[A[m*i:m*i+m] for i in range(m)]
        wn=[int(x) for x in parts[7][1:]]
        bl=[int(x) for x in parts[8][2:]]; balls=[(bl[6*i:6*i+5],bl[6*i+5]) for i in range(int(parts[8][1]))]
        box=[int(x) for x in parts[9][1:]]
        cur=dict(h1=h1,b=b,e=e,X=X,D=D,A=A,wn=wn,balls=balls,box=box,ch=[]); fates.append(("node",cur))
    elif t[0]=="CH":
        i=t.index("H2"); c=t[1:i]; h2=t[i+1:i+7]; ri=t[i+8]; p=t[i+10:i+16]; sg=t[i+17:i+23]; eps,a=t[i+23],t[i+24]
        cur["ch"].append("{ c := %s, h2 := %s, ri := %s, perm := %s, sg := %s, eps := %s, a := %s }"%(L(c),L(h2),ri,L(p),L(sg),eps,a))
P60=1<<60
def nf(d):
    A=d['A']; m=len(A); b=d['b']; e=d['e']; D=d['D']
    be=[sum(x*y for x,y in zip(r,e)) for r in b]; ab=[sum(A[i][j]*be[j] for j in range(m)) for i in range(m)]
    r=max(rr for _,rr in d['balls'])
    at=[]
    for i in range(m):
        for j in range(i,m):
            a2=A[i][j] if i==j else 2*A[i][j]; at.append("(%d, %d, %d, %d)"%(max(a2,0),max(-a2,0),i,j))
    bs=["(%s, %d)"%("["+", ".join("(%d, 0)"%x for x in t)+"]",27*rr*rr) for t,rr in d['balls']]
    return "⟨[%s], [%s], %d, 1, %d, %d, %d, %d, %d, %d, [%s], [], [%s]⟩"%(", ".join(at),", ".join("(%d, %d)"%(max(x,0),max(-x,0)) for x in ab),D,4*81*r*r,525*D*P60,3*D*D,D*D,37*D*P60,27*D,", ".join(bs),", ".join("[]" for _ in b))
names=[]
for k,(ty,d) in enumerate(fates):
    if ty=="s": names.append(".sroot %s"%L(d)); continue
    if ty=="n": names.append(".nadm %s"%L(d)); continue
    nm="node%d"%k; names.append(".node "+nm)
    hl=L(d['h1']); bl=LL(d['b']); B0=d['box'][0]; xs=list(range(-B0,B0+1))
    rest=1
    for Bi in d['box'][1:]: rest*=2*Bi+1
    grp={x:[] for x in xs}
    for chs in d['ch']:
        x=int(chs.split("c := [")[1].split(",")[0].split("]")[0]); grp[x].append(chs)
    gn={}; gparts={}
    hdr="import LRSpectrumFull.Sext6.Gen6.TopData.RepH\n\nnamespace Gen6.Top\n\nset_option Elab.async false\n\n"
    gfiles=[]
    for q,x in enumerate(xs):
        if not grp[x]: gn[x]="([] : List TChild)"; continue
        g="%sg%d"%(nm,q); gn[x]=g
        GP=int(os.environ.get("TOPGRP","400")); pcs=[grp[x][a:a+GP] for a in range(0,len(grp[x]),GP)]
        for u,pc in enumerate(pcs):
            gfiles.append("N%dg%dp%d"%(k,q,u))
            with open(out+"/N%dg%dp%d.lean"%(k,q,u),"w") as f:
                f.write(hdr+"set_option maxHeartbeats 0 in\nnoncomputable def %sp%d : List TChild := [\n    %s]\n\n"%(g,u,",\n    ".join(pc)))
                f.write("theorem %sp%d_ok : %sp%d.all (childOK1 repH %s %s) = true := by decide +kernel\n\nend Gen6.Top\n"%(g,u,g,u,hl,bl))
        gparts[g]=["%sp%d"%(g,u) for u in range(len(pcs))]
    gl="["+", ".join(gn[x] for x in xs)+"]"
    with open(out+"/N%dd.lean"%k,"w") as f:
        f.write("import LRSpectrumFull.Sext6.Gen6.TopData.RepH\n"+"".join("import LRSpectrumFull.Sext6.Gen6.TopData.%s\n"%g for g in gfiles))
        f.write("\nnamespace Gen6.Top\n\nset_option Elab.async false\n\n")
        for g,ps in gparts.items():
            f.write("noncomputable def %s : List TChild := %s\n\n"%(g," ++ ".join(ps)))
            f.write("theorem %s_ok : %s.all (childOK1 repH %s %s) = true := by\n  simp only [%s, List.all_append, Bool.and_true, %s]\n\n"%(g,g,hl,bl,g,", ".join(q+"_ok" for q in ps)))
        f.write("noncomputable def %s : TNode where\n  h1 := %s\n  b := %s\n  e := %s\n  X := %s\n  D := %d\n  adj := %s\n  wn := %s\n  balls := [%s]\n  box := %s\n  fast := %s\n  groups := %s\n\n"%(
            nm,hl,bl,L(d['e']),LL(d['X']),d['D'],LL(d['A']),L(d['wn']),
            ", ".join("{ t := %s, r := %d }"%(L(t),r) for t,r in d['balls']),L(d['box']),nf(d),gl))
        f.write("theorem %s_core : (rootS %s.h1 && nodeCore %s) = true := by decide +kernel\n\nend Gen6.Top\n"%(nm,nm,nm))
    per=max(1,int(os.environ.get("TOPPTS","200000"))//rest); batches=[xs[a:a+per] for a in range(0,len(xs),per)]
    sfiles=[]
    for q,bt in enumerate(batches):
        sfiles.append("N%ds%d"%(k,q))
        with open(out+"/N%ds%d.lean"%(k,q),"w") as f:
            f.write("import LRSpectrumFull.Sext6.Gen6.TopData.N%dd\nimport LRSpectrumFull.Sext6.Gen6.TopAsm6\n\nnamespace Gen6.Top\n\nset_option Elab.async false\n\n"%k)
            for x in bt:
                if x < 0:
                    f.write("theorem %s_s%d : sliceOK %s (%d, %d) %s = true := by decide +kernel\n\n"%(nm,xs.index(x),nm,max(x,0),max(-x,0),gn[x]))
                else:
                    B1=d['box'][1]; qx=xs.index(x)
                    ys=list(range(0,B1+1)) if x==0 else list(range(-B1,B1+1))
                    for y in ys:
                        f.write("theorem %s_s%d_r%d : rowOK %s (%d, 0) (%d, %d) %s = true := by decide +kernel\n\n"%(nm,qx,y+B1,nm,x,max(y,0),max(-y,0),gn[x]))
                    rl="["+", ".join("(%d, %d)"%(max(y,0),max(-y,0)) for y in ys)+"]"
                    bx=" ".join(str(v) for v in d['box'])
                    f.write("theorem %s_s%d : sliceOK %s (%d, 0) %s = true :=\n  slice_of_rows %s %d %s %s rfl\n"%(nm,qx,nm,x,gn[x],nm,x,gn[x],bx))
                    f.write("    (by rw [show rowsOf %d %d = %s from rfl]; simp only [List.all_cons, List.all_nil, Bool.and_true, %s])\n"%(x,B1,rl,", ".join("%s_s%d_r%d"%(nm,qx,y+B1) for y in ys)))
                    f.write("    (by decide +kernel)\n\n")
            f.write("end Gen6.Top\n")
    with open(out+"/N%d.lean"%k,"w") as f:
        f.write("".join("import LRSpectrumFull.Sext6.Gen6.TopData.%s\n"%x for x in sfiles))
        f.write("\nnamespace Gen6.Top\n\nset_option Elab.async false\n\n")
        f.write("theorem %s_ok : fateOK repH (.node %s) = true := by\n  refine fateOK_node repH _ %s_core ?_ ?_\n"%(nm,nm,nm))
        f.write("  · rw [survOK, show %s.groups = %s from rfl, show %s.box.headD 0 = %d from rfl,\n      show rangeZP %d = %s from rfl]\n"%(nm,gl,nm,B0,B0,"["+", ".join("(%d, %d)"%(max(x,0),max(-x,0)) for x in xs)+"]"))
        f.write("    simp only [List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, List.length_cons, List.length_nil, %s]\n    decide\n"%", ".join("%s_s%d"%(nm,q) for q in range(len(xs))))
        f.write("  · rw [show %s.children = %s.flatten from rfl, show %s.h1 = %s from rfl, show %s.b = %s from rfl]\n"%(nm,gl,nm,hl,nm,bl))
        f.write("    simp only [List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil, Bool.and_true, Bool.true_and%s]\n\nend Gen6.Top\n"%"".join(", %s_ok"%g for g in gparts))
nodes=[k for k,(ty,_) in enumerate(fates) if ty=="node"]
with open(out+"/All.lean","w") as f:
    for k in nodes: f.write("import LRSpectrumFull.Sext6.Gen6.TopData.N%d\n"%k)
    f.write("\nnamespace Gen6.Top\n\nnoncomputable def topFates : List Fate := [\n  %s]\n\n"%",\n  ".join(names))
    f.write("theorem topFates_h1 : topFates.map fateH1 = h1Cands := by decide +kernel\n\n")
    f.write("theorem topFates_ok : topFates.all (fateOK repH) = true := by\n  simp only [topFates, List.all_cons, List.all_nil, Bool.and_true, %s]\n"%", ".join("node%d_ok"%k for k in nodes))
    f.write("  decide +kernel\n\nend Gen6.Top\n")
print(len(fates),len(nodes),len(reps))
