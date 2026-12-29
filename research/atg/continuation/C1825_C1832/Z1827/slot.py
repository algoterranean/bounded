"""Actual row-local component progress with fresh signatures and causal raw drift."""
from pathlib import Path
import importlib.util,sys,itertools,random,hashlib
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1827)
sk=Ed25519PrivateKey.generate();pk=sk.public_key()
def restrict(C,s):
    out=[]
    for c in C:
        if any(v in s and s[v]==b for v,b in c):continue
        d=tuple(sorted(set((v,b) for v,b in c if v not in s)))
        if any((v,1-b) in d for v,b in d):continue
        if d not in out:out.append(d)
    return out
def components(C):
    if any(not c for c in C):return [(a.encode(((),)),())]
    rem=list(C);out=[]
    while rem:
        cs=[rem.pop(0)];V={v for v,_ in cs[0]}
        while True:
            ix=[i for i,c in enumerate(rem) if any(v in V for v,_ in c)]
            if not ix:break
            for i in reversed(ix):d=rem.pop(i);cs.append(d);V.update(v for v,_ in d)
        vs=tuple(sorted(V));m={v:i for i,v in enumerate(vs)}
        G=a.encode(tuple(sorted(tuple(sorted((m[v],b) for v,b in c)) for c in cs)))
        out.append((G,vs))
    return sorted(out)
def msg(G,R):return len(G).to_bytes(4,'big')+bytes(G)+R
def lift(F,row,cs,values):
    w=[0]*a.width(a.parse(F))
    for v,b in row.items():w[v]=b
    for G,vs in cs:
        assert a.verify(G,values[G])
        for v,b in zip(vs,a.unmark(values[G])):w[v]=b
    w=a.mark(w);assert a.verify(F,w);return w
def gen(prefix,i,seed):
    h=hashlib.sha256(prefix+bytes([i])+seed).digest()
    rr=random.Random(int.from_bytes(h,'big'));s=2
    C=[];W=[rr.randrange(2) for _ in range(40)];last=1
    for block in range(2+rr.randrange(3)):
        vs=[s+block*7+j for j in range(2+rr.randrange(3))];last=max(last,max(vs))
        # local clauses with at least one literal true under fixture known W
        for _ in range(2+rr.randrange(5)):
            v=rr.choice(vs)
            clause=[(v,W[v]),(rr.choice(vs),rr.randrange(2))]
            if rr.randrange(2):clause.append((rr.randrange(s),rr.randrange(2)))
            C.append(tuple(clause))
        C.append(((vs[-1],0),(vs[-1],1)))
    C.append(((last,0),(last,1)))
    F=a.encode(tuple(C));w=a.mark(W[:last+1]);assert a.verify(F,w)
    rows=[]
    for bits in itertools.product((0,1),repeat=s):
        row=dict(enumerate(bits));rows.append((row,components(restrict(a.parse(F),row))))
    return dict(F=F,w=w,rows=rows,solved={},active={},out=b'')
signs=promos=erasures=glues=drifts=0;allkeys=set();allraw=set();maxslot=0
def reply(z):
    global signs,glues,maxslot
    z['active']={};F=z['F'];sol=z['solved']
    maxslot=max(maxslot,len({G for _,cs in z['rows'] for G,_ in cs}))
    for row,cs in z['rows']:
        if all(G in sol for G,_ in cs):
            w=lift(F,row,cs,sol)
            z['out']=b'P'+bytes(w);glues+=1;return
    out=b'N'+bytes(F)
    for k,(row,cs) in enumerate(z['rows']):
        G=next(G for G,_ in cs if G not in sol)
        R=rng.randbytes(24);sig=sk.sign(msg(G,R));pk.verify(sig,msg(G,R))
        z['active'][k]=(G,R,sig);out+=bytes(G)+R+sig;signs+=1;allkeys.add(G)
    z['out']=out
for run in range(36):
    seed=run.to_bytes(4,'big');S=[]
    def refill(i):
        global drifts
        old=S[i:];del S[i:]
        for j in range(i,3):
            z=gen(b''.join(x['out'] for x in S),j,seed);reply(z)
            if j-i<len(old) and z['F']!=old[j-i]['F']:drifts+=1
            S.append(z);allraw.add(z['F'])
    refill(0)
    steps=0
    while any(z['active'] for z in S):
        old=tuple(len(z['solved']) for z in S)
        i=max(j for j,z in enumerate(S) if z['active'])
        z=S[i];w=a.unmark(z['w'])
        k=next(k for k,(row,_) in enumerate(z['rows']) if all(w[v]==b for v,b in row.items()))
        G,R,sig=z['active'][k];pk.verify(sig,msg(G,R))
        vs=next(vs for GG,vs in z['rows'][k][1] if GG==G)
        u=a.mark(tuple(w[v] for v in vs));assert a.verify(G,u) and G not in z['solved']
        z['solved'][G]=u;erasures+=len(z['active'])+sum(len(x['active']) for x in S[i+1:])
        reply(z);refill(i+1);promos+=1;steps+=1
        assert tuple(len(x['solved']) for x in S)>old
        assert steps<10000
    for z in S:assert z['out'].startswith(b'P')
print('36 actual row-cover causal runs;',promos,'promotions;',signs,'signed row records;',erasures,'erased tokens;',drifts,'raw drifts;',glues,'positive lifts')
print(len(allraw),'global distinct raw keys;',len(allkeys),'global signed core keys; max local distinct rows',maxslot)
