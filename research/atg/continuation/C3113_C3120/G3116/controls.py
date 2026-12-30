"""Literal ER proof-bearing alias frame; actual checked fresh extension refutations."""
from pathlib import Path
import importlib.util,contextlib,io,sys
from itertools import product
base=Path(__file__).resolve().parents[2]
sp=importlib.util.spec_from_file_location('rup3111',base/'C3105_C3112/ROOT3111/controls.py')
R=importlib.util.module_from_spec(sp);sp.loader.exec_module(R)
G,N,Q=R.G,R.N,R.Q
sys.path.insert(0,str(base/'C2537_C2544/R2537'))
import native_prefix as P
H0,H1,HE=R.H0,R.H1,R.HE
HS=H0*3
def signed(F):return [tuple(v+1 if b else -v-1 for v,b in c) for c in F]
def neg(l):return l[0],not l[1]
def obligation(B,C):return B+[[neg(l)] for l in C]
def proof_er(B,C):
    raw=P.raw(obligation(B,C));F=signed(obligation(B,C));n=G.width(obligation(B,C))
    assert bytes(raw)==bytes(Q.mark(N.encode_formula(obligation(B,C))))
    E=P.ER(F,n);t=E.And(-1,-2)
    nt=E.rup((-t,));x=E.rup((-1,));y=E.rup((-2,))
    # Ground fresh t-definition is actually used to derive t and !t.
    ext=E.idx[tuple(sorted((t,1,2),key=lambda x:(abs(x),x)))]
    E.rec.append(['r',[t],[x,y,ext]]);tt=E.add((t,))
    E.rec.append(['r',[],[nt,tt]]);terminal=E.add(())
    records,finish=P.expand(E,terminal);p=P.encode_proof(records,finish)
    assert P.check_er_native(raw,p) and not P.check_er_native(raw,p[:-1])
    # Verify exact fresh gate rows in final ancestry (record ids).
    db=[(set(c),None) for c in F];extids=set()
    for rec in records:
        if rec[0]=='e':
            _,z,a,b=rec
            for c in ((-z,a),(-z,b),(z,-a,-b)):
                if z==t:extids.add(len(db))
                db.append((set(c),None))
        elif rec[0]=='s':
            _,a,b,pivot,c=rec;db.append((set(c),(a,b)))
        elif rec[0]=='w':
            _,a,c=rec;db.append((set(c),(a,)))
        else:db.append((set(rec[1]),None))
    todo=[finish];seen=set()
    while todo:
        i=todo.pop()
        if i in seen:continue
        seen.add(i)
        if db[i][1]:todo.extend(db[i][1])
    assert extids&seen
    return p,len(records),len(extids&seen)
def payload(drops,proofs):
    b=list(R.gamma(len(drops)))
    for i,p in zip(drops,proofs):b+=R.gamma(i)+R.gamma(len(p))+tuple(p)
    return b
def frame(body,drops,proofs):
    return [HS]+[H1 if b else H0 for b in payload(drops,proofs)]+[HE]+body
def normalize(raw):
    F=G.parse(raw);identity=(0,)+tuple(raw),None
    if F is None:return identity
    if F[:1]!=[HS]:return R.normalize(raw)
    i=1;bits=[]
    while i<len(F) and F[i] in (H0,H1):
        bits.append(int(F[i]==H1));i+=1
    if i>=len(F) or F[i]!=HE:return identity
    body=F[i+1:];j=0
    def nat():
        nonlocal j
        z=0
        while j<len(bits) and not bits[j]:j+=1;z+=1
        if j+z>=len(bits):raise ValueError
        n=0
        for b in bits[j:j+z+1]:n=2*n+b
        j+=z+1;return n-1
    try:
        cnt=nat()
        if cnt>len(bits)-j:raise ValueError
        drops=[];ps=[]
        for _ in range(cnt):
            k=nat();ell=nat()
            if ell>len(bits)-j:raise ValueError
            drops.append(k);ps.append(bytes(bits[j:j+ell]));j+=ell
        if j!=len(bits) or drops!=sorted(set(drops)) or any(k>=len(body) for k in drops):raise ValueError
    except ValueError:return identity
    B=[c for k,c in enumerate(body) if k not in set(drops)]
    for k,p in zip(drops,ps):
        if not P.check_er_native(P.raw(obligation(B,body[k])),p):return identity
    key,desc=G.normalize(N.encode_formula(B));assert desc is not None
    return key,(G.width(F),desc,0)
core=[[(0,True),(1,True)]];key0=normalize(N.encode_formula(core))[0]
checks=rejects=records=ancestry=0;packets=[]
for seed in (0,1,2):
    body,drops,_,z=R.mk_alias(core,seed)
    B=[c for i,c in enumerate(body) if i not in drops]
    proof,rec,anc=proof_er(B,body[drops[0]])
    records+=rec;ancestry+=anc
    raw=N.encode_formula(frame(body,drops,[proof]))
    key,d=normalize(raw);assert key==key0 and d is not None
    for a in product(range(2),repeat=2):
        w=R.lift(d,a);assert R.project(d,w)==list(a)
        assert N.raw_verify(raw,w)==N.raw_verify(key[1:],a);checks+=1
    for bad in (proof[:-1],bytes([1])+proof):
        badraw=N.encode_formula(frame(body,drops,[bad]))
        assert normalize(badraw)[1] is None;rejects+=1
    # Remove unrelated core clause: proof isn't for same premise now.
    badbody=[c for c in body if c!=core[0]]
    badidx=[badbody.index(body[drops[0]])]
    assert normalize(N.encode_formula(frame(badbody,badidx,[proof])))[1] is None;rejects+=1
    if seed in (0,2):packets.append(R.packet(raw,R.lift(d,(1,0))))
assert len(packets)==2 and packets[0]!=packets[1]
print('actual ER proof-bearing aliases',3,'actual proof records',records,'fresh gate rows in terminal ancestry',ancestry,
      'coherent raw Val checks',checks,'bad proof/premise rejects',rejects,'actual Q packets',len(packets),
      'different full raw widths',packets[0].n,packets[1].n)
