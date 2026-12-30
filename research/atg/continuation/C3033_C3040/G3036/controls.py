"""Native mixed ER equality of actual affine signatures; rank-based pruning."""
from pathlib import Path
from collections import deque
import itertools,collections,sys
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2865_C2872/R2865'),str(base/'C2537_C2544/R2537')]
import menu as M
import native_prefix as P
rank=int(sys.argv[1]) if len(sys.argv)>1 else 3
assert 3<=rank<=5
F=[]
for j in range(rank):
    F.extend([M.cl([(j,False),(rank,True)]),M.cl([(j,True),(rank,False)])])
n=rank+1;q=3;H=[];owners=[];slots={};pairs=list(itertools.combinations(range(q),2))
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
# Actual recognized affine macro output table (mask,offset).
aff={v:(1<<v,False) for v in range(q*n)}
def litexpr(l):
    m,b=aff[abs(l)-1];return m,b^(l<0)
def checkdef(z,a,b):
    assert z>0 and any(t[0]=='e' and t[1]==z and set(t[2:])=={a,b} for t in E.rec)
def xor(a,b):
    u=E.And(a,-b);v=E.And(-a,b);out=E.Or(u,v)
    # Verify the actual signed AND/OR macro grammar, not a semantic guess.
    checkdef(u,a,-b);checkdef(v,-a,b);checkdef(-out,-u,-v)
    ma,ba=litexpr(a);mb,bb=litexpr(b)
    aff[abs(out)-1]=(ma^mb,ba^bb^(out<0))
    return out
sig=[]
for i in range(q):
    f={1<<j:i*n+j+1 for j in range(rank)}
    for m in range(1,1<<rank):
        if m in f:continue
        j=m&-m;f[m]=xor(f[j],f[m^j])
    sig.append([f[m] for m in range(1,1<<rank)])
def extension_indices():
    k=len(H);out=set()
    for r in E.rec:
        if r[0]=='e':out.update(range(k,k+3));k+=3
        else:k+=1
    assert k==len(E.db);return out
def filtered_rup(c,allowed):
    # Actual explicit unit hints, with original distinction rows and
    # other derived sign clauses deliberately excluded.
    c=tuple(sorted(set(c),key=lambda x:(abs(x),x)));a={};todo=deque();hints=[]
    def assign(x):
        v=abs(x);b=x>0
        if v in a:return a[v]==b
        a[v]=b;todo.append(x);return True
    def visit(i):
        u=[]
        for l in E.db[i]:
            if abs(l) not in a:u.append(l)
            elif a[abs(l)]==(l>0):return True
        if len(u)==0:hints.append(i);return False
        if len(u)==1:hints.append(i);return assign(u[0])
        return True
    for l in c:assert assign(-l)
    flag=False
    for i in E.units:
        if i in allowed and not visit(i):flag=True;break
    while todo and not flag:
        v=todo.popleft()
        for i in E.occ[-v]:
            if i in allowed and not visit(i):flag=True;break
    assert flag,('filtered RUP failed',c)
    E.rec.append(['r',list(c),hints]);return E.add(c)
pair_indices=[]
for i,j in pairs:
    same=[];components=[]
    for a,b in zip(sig[i],sig[j]):
        p=E.And(a,b);r=E.And(-a,-b);same.append(E.Or(p,r));components.append((p,r))
    eqsig=E.AndAll(same)
    # First signature row is original anchor. Distinct witnesses cannot
    # have the same anchor; prove its mismatch, hence ¬whole equality.
    p,r=components[0];E.rup((-p,));E.rup((-r,));E.rup((-same[0],))
    h=E.rup((-eqsig,))
    allowed=set(range(q*len(F)))|extension_indices()|{h}
    a,b=i*n+1,j*n+1
    pair_indices.extend([filtered_rup((a,b),allowed),filtered_rup((-a,-b),allowed)])
hunit=filtered_rup((1,),set(pair_indices));terminal0=filtered_rup((),set(pair_indices)|{hunit})
records,terminal=P.expand(E,terminal0);proof=P.encode_proof(records,terminal)
raw=P.raw([sorted(c) for c in H]);assert P.check_er_native(raw,proof) and not P.check_er_native(raw,proof[:-1])
print('actual affine signature mixed ER raw/proof/records',len(raw),len(proof),len(records),flush=True)
# Import exact prior proof flatten and prefix restriction, changing only
# boundary-label enumeration to verified affine image.
old=base/'C3025_C3032/G3028/controls.py';s=old.read_text()
part=s[s.index('# Flatten extension'):s.index('order=(1,2,0,3)')]
part=part.replace('frozenset() if v in base else frozenset((v//n,))','frozenset() if v>=q*n else frozenset((v//n,))')
start=part.index('    forbidden=[set()')
end=part.index('        for z,a,b,k in ext:',start)
part=part[:start]+'''    menus=[affine_menu(js,base) for js in Ji]
    forbidden=[set() for _ in range(q)];count=collections.Counter()
    for key in itertools.product(*menus):
        r=base.copy()
        for js,ks in zip(Ji,key):
            for v,b in zip(js,ks):
                assert v not in r or r[v]==b
                r[v]=b
'''+part[end:]
part=part.replace('len(forbidden[i])==2**len(Ji[i])','len(forbidden[i])==len(menus[i])')
part=part.replace("'pure boundary',len(J)","'pure boundary',len(J),'image sizes',list(map(len,menus))")
part=part.replace('return i,count,len(J)','return i,count,len(J),math.prod(map(len,menus))')
import math
rank_checks=0
def affine_menu(js,fixed):
    global rank_checks
    off=0;columns={};fallback=[]
    for k,v in enumerate(js):
        if v in fixed:
            if fixed[v]:off^=1<<k
            continue
        if v not in aff:
            fallback.append(1<<k);continue
        m,b=aff[v]
        if b:off^=1<<k
        while m:
            low=m&-m;m^=low;z=low.bit_length()-1
            if z in fixed:
                if fixed[z]:off^=1<<k
            else:columns[z]=columns.get(z,0)^(1<<k)
    piv={}
    for a in list(columns.values())+fallback:
        while a:
            j=a.bit_length()-1
            if j in piv:a^=piv[j]
            else:piv[j]=a;break
    values=[off]
    for a in piv.values():values += [v^a for v in values]
    assert len(set(values))==len(values)==2**len(piv)
    menu=[tuple(bool(v>>k&1) for k in range(len(js))) for v in values]
    # Reference only: compute actual declared pure gate values on every
    # remaining local input assignment, not just satisfying F. This is
    # independent of the rank algorithm and excluded from its complexity.
    if js:
        i=next(iter(color[js[0]]))
        free=[v for v in range(i*n,(i+1)*n) if v not in fixed]
        ref=set()
        for bs in itertools.product((False,True),repeat=len(free)):
            rr=fixed|dict(zip(free,bs))
            for z,a,b,j in ext:
                if color[z] in (frozenset(),frozenset((i,))):
                    rr[z]=(rr[abs(a)-1]==(a>0)) and (rr[abs(b)-1]==(b>0))
            ref.add(tuple(rr[v] for v in js));rank_checks+=1
        assert ref==set(menu)
    return menu
exec(part,globals())
# Verify all designated pure inputs into mixed gates were actual affine
# endpoints of recognizable XOR macros or original private inputs.
all_boundary=set()
for z,a,b,j in ext:
    if len(color[z])>1:
        for l in (a,b):
            v=abs(l)-1
            if len(color[v])==1:all_boundary.add(v)
assert all_boundary<=aff.keys()
ancestry_boundary=set()
for z,a,b,j in ext:
    if len(color[z])>1 and any(k in ax for k in range(j,j+3)):
        ancestry_boundary.update(v for v in (abs(a)-1,abs(b)-1) if len(color[v])==1)
assert ancestry_boundary==all_boundary
print('all affine boundary wires active in mixed final ancestry',len(ancestry_boundary),flush=True)
# Exact generic prefix extraction (F has two actual witnesses, not used
# to compute its branch labels). Every branch uses affine image super-set.
order=tuple(range(1,rank))+(0,rank);front=[()];truth={(False,)*n,(True,)*n};cnt=collections.Counter();peak=0;peakbranches=0
for t in range(n):
    front=[p+(b,) for p in front for b in (False,True)]
    while len(front)>2:
        prefs=front[:3];i,c,m,b=boundary_prune(prefs,order)
        cnt.update(c);peak=max(peak,m);peakbranches=max(peakbranches,b)
        bad=prefs[i];assert not any(tuple(w[j] for j in order)[:len(bad)]==bad for w in truth)
        front.remove(bad)
    assert all(tuple(w[j] for j in order)[:t+1] in front for w in truth)
Fraw=P.raw([sorted(c) for c in F])
out=[]
for p in front:
    w=[False]*n
    for j,b in zip(order,p):w[j]=b
    if all(any(w[abs(l)-1]==(l>0) for l in c) for c in P.parse_raw(Fraw)):out.append(tuple(w))
assert set(out)==truth and peak==3*((1<<rank)-1) and peakbranches<2**peak
print('exact full witness extraction',len(out),'static affine boundary',peak,'max branch labels',peakbranches,'vs raw',2**peak,dict(cnt),'actual affine reference labels',rank_checks,flush=True)
