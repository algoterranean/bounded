"""Actual G3020 full raw arithmetic source and genuinely mixed ER boundary."""
from pathlib import Path
import itertools,collections,sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2865_C2872/R2865'),str(base/'C2537_C2544/R2537')]
import menu as M
import native_prefix as P
p=base/'C3017_C3024/G3020/controls.py';src={'__file__':str(p),'__name__':'g3020'}
exec(p.read_text(),src)
h=3;V=1;edges=[]
Fraw,builder0,rows0=src['full_rows'](h,V,edges);F=list(map(M.cl,rows0));n=builder0.n;q=3;H=[];owners=[];slots={};pairs=list(itertools.combinations(range(q),2))
for i in range(q):
    H.extend(M.cl((i*n+v,b) for v,b in c) for c in F);owners.extend([i]*len(F))
nvar=q*n
for i,j in pairs:
    sels=[]
    for v in range(n):
        for b in (False,True):
            s=nvar;nvar+=1;slots[i,j,v,b]=s;sels.append((s,True))
            H.extend([M.cl([(s,False),(i*n+v,b)]),M.cl([(s,False),(j*n+v,not b)])]);owners.extend([None,None])
    H.append(M.cl(sels));owners.append(None)
def cint(c):return tuple(v+1 if b else -v-1 for v,b in c)
E=P.ER([cint(c) for c in H],nvar)
for i in range(q):src['q_clauses'](E,h,V,i*n)
# A pure local extension anchor genuinely depends on actual two root
# bits, but under visible guards it equals least-significant bit.
anchors=[E.And(i*n+1,-i*n-2) for i in range(q)]
for i,a in enumerate(anchors):E.rup((-(i*n+1),a))
def manual(c,u,v):
    c=tuple(sorted(set(c),key=lambda x:(abs(x),x)))
    E.rec.append(['r',list(c),[u,v]]);return E.add(c)
for i,j in pairs:
    a,b=anchors[i],anchors[j]
    for l,r in [(a,b),(-a,-b)]:
        z=E.And(l,r);hh=E.rup((-z,));ax=E.idx[tuple(sorted((z,-l,-r),key=lambda x:(abs(x),x)))]
        manual((-l,-r),hh,ax)
E.rup((anchors[0],));terminal0=E.rup(())
records,terminal=P.expand(E,terminal0);proof=P.encode_proof(records,terminal)
raw=src['raw_stream']([sorted(c) for c in H])
assert P.check_er_native(raw,proof) and not P.check_er_native(raw,proof[:-1])
print('CRT full arithmetic mixed native raw',len(raw),'proof',len(proof),'records',len(records),flush=True)
# Same exact branch-restriction algorithm as the small fixture; all
# source clauses include entire original arithmetic and full private bits.
s=(Path(__file__).with_name('controls.py')).read_text()
part=s[s.index('# Flatten extension'):s.index('order=(1,2,0,3)')]
# Avoid excessive per-prefix log output (aggregate all branch counts).
part=part.replace("print('prefix',prefs,'pure boundary',len(J),'branch counts',dict(count),'forbidden sizes',list(map(len,forbidden)),'prune',i,flush=True)","pass")
exec(part,globals())
order=(2,3,0,1)+tuple(range(4,n));front=[()]
truth={src['lift'](builder0,h,(x,)) for x in (1,h-1)}
cnt=collections.Counter();peak=0
for t in range(n):
    front=[p+(b,) for p in front for b in (False,True)]
    while len(front)>2:
        prefs=front[:3];i,c,m=boundary_prune(prefs,order);cnt.update(c);peak=max(peak,m)
        bad=prefs[i];assert not any(tuple(w[j] for j in order)[:len(bad)]==bad for w in truth)
        front.remove(bad)
    assert all(tuple(w[j] for j in order)[:t+1] in front for w in truth)
Frawvis=src['N'].encode_formula(rows0)
out=[]
for p in front:
    w=[False]*n
    for j,b in zip(order,p):w[j]=b
    if src['N'].raw_verify(Frawvis,w):out.append(tuple(w))
assert set(out)==truth and peak>0 and cnt['derived']>0
print('actual CRT full witness width',n,'extracted',len(out),'peak boundary',peak,dict(cnt),flush=True)
