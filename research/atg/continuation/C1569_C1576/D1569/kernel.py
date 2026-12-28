"""Metadata-free local partial-functional kernel on actual marked raw CNF.
Each local relation is the conjunction of literal original clauses within
its scope. No assumed gate annotations or omitted residual constraints."""
from pathlib import Path
from itertools import product,combinations
import importlib.util,sys,random
P=Path(__file__).resolve().parents[2]/"C1521_C1528"/"D1524"/"sandwich.py"
spec=importlib.util.spec_from_file_location("kernel_native",P.parents[2]/"C1201"/"native_wrapper1130.py")
N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)
src=P.read_text();exec(src[src.index("def mark("):src.index("TAG0=")])
def clause(c,a):return any(a[j]==b for j,b in c)
def variables(cs):return sorted({j for c in cs for j,_ in c})
def relations(cs,r=3):
    V=variables(cs);out=[]
    scopes=[frozenset(j for j,_ in c) for c in cs]
    for k in range(1,min(r,len(V))+1):
        for scope in combinations(V,k):
            ss=set(scope);idx=tuple(i for i,s in enumerate(scopes) if s<=ss)
            if not idx:continue
            # actual original local clauses, no trust in tags or auxiliary declarations
            for y in scope:
                xs=tuple(j for j in scope if j!=y);table={};functional=True
                for b in product((0,1),repeat=len(xs)):
                    a=dict(zip(xs,b));possible=[]
                    for z in (0,1):
                        a[y]=z
                        if all(clause(cs[i],a) for i in idx):possible.append(z)
                    if len(possible)>1:functional=False;break
                    table[b]=possible[0] if possible else None
                if functional:out.append((y,xs,table,idx))
    return out
def close(V,E,seeds):
    known=set(seeds);path=[]
    while True:
        start=len(known)
        for e in E:
            y,xs,_,_=e
            if y not in known and all(x in known for x in xs):
                known.add(y);path.append(e)
        if len(known)==start:break
    return path if known==set(V) else None
def generator(cs,budget,r=3):
    V=variables(cs);E=relations(cs,r)
    for k in range(min(budget,len(V))+1):
        for seed in combinations(V,k):
            path=close(V,E,seed)
            if path is not None:return seed,path
    return None
def complete(F,seed,path,b):
    cs=parse(F);a=dict(zip(seed,b))
    for y,xs,table,_ in path:
        z=table[tuple(a[x] for x in xs)]
        if z is None:return None
        a[y]=z
    if not all(clause(c,a) for c in cs):return None
    w=mark(tuple(a.get(i,0) for i in range(width(cs))))
    assert verify(F,w);return w
def solve(F,budget):
    cs=parse(F)
    if cs is None:return "malformed",None
    gp=generator(cs,budget)
    if gp is None:return "escape",None
    seed,path=gp
    for b in product((0,1),repeat=len(seed)):
        w=complete(F,seed,path,b)
        if w is not None:return "yes",w
    return "no",None
def gate(y,xs,f):
    # canonical clauses forbid each wrong output on every input combination.
    return tuple(tuple((j,1-b) for j,b in zip((*xs,y),(*a,1-f(a))))
                 for a in product((0,1),repeat=len(xs)))
def exact_witnesses(F):return [mark(w) for w in product((0,1),repeat=width(parse(F))) if verify(F,mark(w))]
def bank_section(F,seed,path,base,w):
    # all selected relation groups must be total, and all clauses accounted for
    cs=parse(F);base=set(base);used=set()
    assert all(all(z is not None for z in table.values()) for _,_,table,_ in path)
    for _,_,_,idx in path:used.update(idx)
    for j,c in enumerate(cs):
        if j not in used and j not in base and not any((x,1-b) in c for x,b in c):
            return None
    return complete(F,seed,path,tuple(unmark(w)[j] for j in seed))
if __name__=="__main__":
    rng=random.Random(1569);cases=proj=0
    for v in (1,2,3):
        for _ in range(30):
            cs=[]
            for y in range(v,v+4):
                xs=tuple(rng.sample(range(y),min(2,y)))
                cs.extend(gate(y,xs,lambda a:sum(a)%2))
            # extra arbitrary residual constraints; no assumption they are definitions
            for j in range(3):
                cs.append(tuple((x,rng.randrange(2)) for x in rng.sample(range(v+4),3)))
            rng.shuffle(cs);F=enc(cs)
            gp=generator(parse(F),v);assert gp is not None
            seed,path=gp
            got=solve(F,v);ws=exact_witnesses(F);assert (got[0]=="yes")==bool(ws)
            for w in ws:
                recovered=complete(F,seed,path,tuple(unmark(w)[j] for j in seed))
                assert recovered is not None and all(unmark(recovered)[j]==unmark(w)[j] for j in variables(parse(F)))
                proj+=1
            cases+=1
    # Genuine upper-width massive deterministic extension, original seed 0,1.
    cs=[]
    for y in range(2,32):cs+=list(gate(y,(y-1,y-2),lambda a:a[0]^a[1]))
    F=enc(cs);status,w=solve(F,2);assert status=="yes" and verify(F,w)
    # No local definition scope ≤3 although unique satisfying witness:
    # one full-width clause excludes each nonzero assignment.
    unique=enc(tuple(tuple((i,1-b) for i,b in enumerate(a)) for a in product((0,1),repeat=4) if any(a)))
    assert len(exact_witnesses(unique))==1 and solve(unique,3)[0]=="escape"
    # SAT with many assignments is also a trivial escape.
    taut=enc(tuple(((i,0),(i,1)) for i in range(5)));assert solve(taut,3)[0]=="escape"
    # Genuine minimal unsat core (x and not x); proper clause bank witness.
    core=[((0,1),),((0,0),)]
    for admitted in (0,1):
        base=[core[admitted]];cs=base+list(gate(1,(0,),lambda a:1-a[0]))
        F=enc(cs);path=close(variables(cs),relations(cs),(0,));assert path is not None
        # Local all-clauses relation may include the base unit, yielding partial
        # gate table. Use exact definition sub-group instead for total bank lift.
        defs=cs[1:];table={(b,):1-b for b in (0,1)}
        pp=[(1,(0,),table,tuple(range(1,len(cs))))]
        w=mark((1-admitted,));assert verify(enc(base),w)
        result=bank_section(F,(0,),pp,(0,),w);assert result is not None and verify(F,result)
        bad=enc(cs+[((1,1-admitted),)])
        assert bank_section(bad,(0,),pp,(0,),w) is None
    print(dict(random_gate_residual_cases=cases,actual_witness_reconstructions=proj,wide_chain_variables=32,unique_escape=1,tautological_escape=1,bank_sections=2,bank_residual_rejections=2))
