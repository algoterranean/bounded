import sys,random,contextlib,io,importlib.util
from pathlib import Path
from actual_source import *
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'C2537_C2544/R2537'))
sys.path.insert(0,str(BASE/'C2537_C2544/D2538'))
from native_prefix import check_er_native,parse_raw,encode_proof
from ef_signed import convert,check_ef
spec=importlib.util.spec_from_file_location('roottoy',BASE/'C2561_C2568/ROOT2567/controls.py')
roottoy=importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):spec.loader.exec_module(roottoy)
rng=random.Random(2580)
clauses=bits=boundary=0
for m,T,C,h in [(1,2,3,1),(2,3,4,1),(3,5,5,1),(1,1,3,2),(2,2,3,2),(1,2,1,1),(1,2,2,1)]:
    F=build(m,T,C,h);w=direct(m,T,C,h)
    assert sat(F,w)
    if h==1:assert F==roottoy.build_explicit(m,T,C)
    raw=encode_raw(F);at=0
    for k,cl in enumerate(F):
        assert raw_prefix(k,m,T,C,h)==at
        at+=6+sum(3*v+9 for v,s in cl)
        boundary+=1
    assert at+1==len(raw)
    assert raw_prefix(len(F),m,T,C,h)==len(raw)-1
    sample=range(len(raw)) if len(raw)<15000 else rng.sample(range(len(raw)),min(16000,len(raw)))
    for pos in sample:
        assert raw_bit(pos,m,T,C,h)==raw[pos]
        bits+=1
    assert raw_bit(len(raw)-1,m,T,C,h)==1
    clauses+=len(F)
print('Actual rectangular clauses',clauses,'exact raw boundaries',boundary,'indexed raw bits',bits)

# Actual first-left receipt generator: uses only local prefix bits, no
# complete witness oracle. Return None when local bit false, otherwise
# native explicit ER refutation of the raw CNF + previous units + trial false.
def receipt(F,prefix,m,T,C,h):
    A,I,R,P,L=sizes(m,T,C,h);j=len(prefix)
    x,r=divmod(j,A);t,rc=divmod(r,I);cell,bit=divmod(rc,h)
    if t==0:
        val=initial(x,rc,m,h);idx=x*P+rc;parents=[]
    else:
        parents=[x*A+((t-1)*C+(cell+nb-1)%C)*h+k for nb in range(3) for k in range(h)]
        assert all(k<j for k in parents)
        bits=[bool(prefix[k]) for k in parents]
        val=fixture_rule(bits,bit,h)
        pat=sum(int(b)<<(3*h-i-1) for i,b in enumerate(bits))
        idx=x*P+I+((((t-1)*C+cell)*h+bit)*R+pat)
    if not val:return None
    G=F+[[(i,bool(b))] for i,b in enumerate(prefix)]+[[(j,False)]]
    raw=encode_raw(G);db=parse_raw(raw);rec=[]
    cur=idx
    # Dedup parent indices for wrapped small cyclic cells.
    for v in dict.fromkeys(parents):
        unit=len(F)+v
        lit=(v+1) if prefix[v] else -(v+1)
        p=-lit
        assert p in db[cur] and -p in db[unit]
        clause=(db[cur]-{p})|(db[unit]-{-p})
        rec.append(['s',cur,unit,p,sorted(clause)])
        cur=len(db);db.append(clause)
    p=j+1;unit=len(F)+j
    assert db[cur]==frozenset([p]) and db[unit]==frozenset([-p])
    rec.append(['s',cur,unit,p,[]]);cur=len(db);db.append(frozenset())
    proof=encode_proof(rec,cur)
    assert check_er_native(raw,proof)
    assert not check_er_native(raw,proof[:-1])
    return raw,proof,len(rec)

receipts=nodes=ef=0;largest=0
for m,T,C,h in [(1,1,3,1),(2,2,4,1),(1,1,3,2),(1,2,1,1),(1,2,2,1)]:
    F=build(m,T,C,h);w=direct(m,T,C,h)
    prefix=[]
    for j in range(len(w)):
        r=receipt(F,prefix,m,T,C,h)
        bit=r is not None
        assert bit==w[j]
        if bit:
            raw,proof,k=r
            receipts+=1;nodes+=k;largest=max(largest,len(proof))
            assert k<=3*h+1
            # one genuine original EF conversion for small noninitial and initial receipts.
            if m==1 and T==1 and C==3 and h==1 and ((j//C)%2==0 and ef==0 or (j//C)%2==1 and ef==1):
                e=convert(raw,proof)
                assert check_ef(raw,e)
                assert not check_ef(raw,e[:-1])
                Path(f'local{ef}.raw.bits').write_bytes(raw)
                Path(f'local{ef}.er.bits').write_bytes(proof)
                Path(f'local{ef}.ef.bits').write_bytes(e)
                ef+=1
        prefix.append(bit)
    assert sat(F,prefix) and prefix==w
print('Actual first-left native ER receipts',receipts,'resolution records',nodes,'max proof bits',largest,'actual EF conversions',ef)

# Weighted DFS vs first-left sibling bound for arbitrary finite positive sets.
from itertools import product
checks=0
for v in range(1,7):
  for _ in range(48):
    words=list(product((0,1),repeat=v));good={w for w in words if rng.randrange(4)==0}
    if not good:continue
    w=min(good)
    neg={p for j in range(v+1) for p in product((0,1),repeat=j)
         if not any(x[:j]==p for x in good) and rng.randrange(3)==0}
    def dfs(p):
      if p in neg:return None,1
      if len(p)==v:return (p if p in good else None),1
      l,a=dfs(p+(0,))
      if l is not None:return l,1+a
      r,b=dfs(p+(1,));return r,1+a+b
    ans,k=dfs(())
    assert ans==w
    budget=v+1+sum(1 if w[:i]+(0,) in neg else (1<<(v-i))-1 for i,b in enumerate(w) if b)
    assert k<=budget
    checks+=1
print('Weighted first-left DFS checks',checks)
