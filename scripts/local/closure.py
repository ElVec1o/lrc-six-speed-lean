import re,sys,os
root=sys.argv[1]; start=sys.argv[2]
seen={}; stack=[start]; ext=set()
def imports(p):
    s=open(p,encoding='utf8').read()
    out=[]; i=0
    while True:
        m=re.match(r'\s*',s[i:]); i+=m.end()
        if s.startswith('--',i): i=s.find('\n',i); i=len(s) if i<0 else i; continue
        if s.startswith('/-',i): j=s.find('-/',i); i=j+2; continue
        m=re.match(r'(?:public\s+)?import\s+(\S+)',s[i:])
        if m: out.append(m.group(1)); i+=m.end(); continue
        break
    return out
while stack:
    m=stack.pop()
    if m in seen: continue
    if not m.startswith('LRSpectrumFull'): ext.add(m); continue
    p=os.path.join(root,m.replace('.','/')+'.lean')
    if not os.path.exists(p): seen[m]=None; print("MISSING",m,file=sys.stderr); continue
    seen[m]=imports(p); stack+=seen[m]
for m in sorted(seen): print(m)
open(sys.argv[3],'w').write('\n'.join(sorted(ext))+'\n')
