import random, importlib.util, sys, struct
from pathlib import Path
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
rng=random.Random(1818)
base=Path(__file__).resolve().parents[2]
spec=importlib.util.spec_from_file_location('proofkeys', base/'C1513_C1520/A1518/proofkeys.py')
A=importlib.util.module_from_spec(spec);sys.modules[spec.name]=A;spec.loader.exec_module(A)

def gateclauses(g,a,b,op):
    if op=='OR': return [(g,-a),(g,-b),(-g,a,b)]
    return [(-g,a),(-g,b),(g,-a,-b)]
def proof(n, gates, bothtrue):
    m=n+len(gates);C=[];pairs={};local=[]
    for v in range(1,n+1):
        x=v;y=m+v;pairs[v]=(len(C),len(C)+1);C.extend((frozenset((x,y)),frozenset((-x,-y))))
    for k,(a,b,op) in enumerate(gates,n+1):
        ix=len(C); C.extend(map(frozenset,gateclauses(k,a,b,op)))
        iy=len(C); C.extend(map(frozenset,gateclauses(m+k,m+a,m+b,'AND' if op=='OR' else 'OR')))
        local.append((k,a,b,op,ix,iy))
    u=len(C); C.append(frozenset((m if bothtrue else -m,)))
    v=len(C); C.append(frozenset((2*m if bothtrue else -2*m,)))
    rows=list(C);p=[]
    def res(i,j,l):
        assert l in rows[i] and -l in rows[j]
        rows.append((rows[i]-{l})|(rows[j]-{-l}));p.append(['r',i,j,l]);return len(rows)-1
    for k,a,b,op,ix,iy in local:
        # OR output o; AND output d; matching inputs oa,ob and da,db.
        if op=='OR': o,d,oa,ob,da,db,io,id=k,m+k,a,b,m+a,m+b,ix,iy
        else:o,d,oa,ob,da,db,io,id=m+k,k,m+a,m+b,a,b,iy,ix
        pa,na=pairs[a];pb,nb=pairs[b]
        # o OR d from complementary inputs and gate clauses.
        ra=res(pa,io,oa);rb=res(pb,io+1,ob)
        t=res(ra,id+2,da);pos=res(rb,t,db)
        assert rows[pos]==frozenset((o,d))
        # Not o OR not d.
        ra=res(id,na,da);rb=res(id+1,nb,db)
        t=res(io+2,ra,oa);neg=res(t,rb,ob)
        assert rows[neg]==frozenset((-o,-d))
        pairs[k]=(pos,neg)
    pos,neg=pairs[m]
    if bothtrue:t=res(u,neg,m);fin=res(v,t,2*m)
    else:t=res(pos,u,m);fin=res(t,v,2*m)
    assert not rows[fin] and A.check_er(2*m,C,p)
    return len(p)

def evaluate(bits,gates,dual=False):
    vals=[None]+list(bits)
    for a,b,op in gates:
        ormode=(op=='OR')!=dual
        vals.append(vals[a] or vals[b] if ormode else vals[a] and vals[b])
    return vals[-1]
proofs=steps=masks=unsafe=0
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
def frame(*xs):return b''.join(struct.pack('>I',len(x))+x for x in xs)
for _ in range(1200):
    n=rng.randrange(2,9);gates=[]
    for j in range(n+1,n+rng.randrange(1,35)):
        a,b=rng.sample(range(1,j),2);gates.append((a,b,rng.choice(('AND','OR'))))
    if not gates:gates.append((1,2,'AND'))
    for case in (False,True):steps+=proof(n,gates,case);proofs+=1
    for _ in range(25):
        d=[bool(rng.randrange(2)) for _ in range(n)]
        assert evaluate(d,gates,True)==(not evaluate([not x for x in d],gates));masks+=1
        v=[bool(rng.randrange(2)) for _ in range(n)]
        if evaluate(v,gates) and not evaluate([not x for x in d],gates):
            selected=next(i for i in range(n) if d[i] and v[i])
            G=frame(b'local-core',selected.to_bytes(2,'big'));R=rng.randbytes(32)
            sig=sk.sign(frame(G,R));pk.verify(sig,frame(G,R));unsafe+=1
print(f'{proofs} actual pinned ER dual-counterexample refutations; {steps} resolution proof steps; {masks} dual mask controls; {unsafe} genuine signed-intersection fixtures')
