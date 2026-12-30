"""Actual proof-checked sufficient projection on native private code bits."""
from pathlib import Path
import importlib.util,contextlib,io
from itertools import product
base=Path(__file__).resolve().parents[2]
sp=importlib.util.spec_from_file_location('g3124',base/'C3121_C3128/G3124/controls.py')
T=importlib.util.module_from_spec(sp)
with contextlib.redirect_stdout(io.StringIO()):sp.loader.exec_module(T)
S,R,G,N,Q,P=T.S,T.R,T.G,T.N,T.Q,T.P
h=5
# Actual literal native transition code, all run-time tests use exact parsed
# code. Private active destination bits occur on unreachable state 1.
q=3;rows0=[N.Row(q+1,(0,)*5+(1,)*6)]*(q*N.SCAN_D)
indices=[N.scan_index(1,i,(0,)*5) for i in range(4)]
indices.append(N.scan_index(1,0,(1,0,0,0,0)))
for p in indices:rows0[p]=N.Row(0,(0,)*5+(1,)*6)
E0=bytearray(N.serialize(rows0,q,5))
positions=[q+1+i*(N.width(q)+22)+N.width(q)-1 for i in indices]
assert all(E0[p]==0 for p in positions)
# Actual source circuit D over active code bits, parity g then gated key
# signs o_i=g AND x_i. Raw current key contains h independently selected units.
D=[];g=0;nextv=h;gates=[]
def new(a,b,t):
    global nextv
    z=nextv;nextv+=1;D.extend(G.gclauses(a,b,z,t));gates.append((a,b,z,t));return z
for j in range(1,h):g=new(g,j,(0,1,1,0))
outputs=[new(g,j,(0,0,0,1)) for j in range(h)]
w0=nextv;nextv+=1;w1=nextv;nextv+=1;D.extend([[(w0,True)],[(w1,False)]])
# Source observation parity=0. Certified target bits include chosen physical
# mismatch's three signed literals and all current raw key sign outputs.
goals=[(w0,True),(w1,False),(g,False)]+[(v,False) for v in outputs]
proofs=[];rec_count=0
for v in goals:
    B=D+[[(g,False)],[(v[0],not v[1])]]
    F=S.signed(B);E=P.ER(F,G.width(B));t=E.rup(())
    rs,fin=P.expand(E,t);p=P.encode_proof(rs,fin)
    assert P.check_er_native(P.raw(B),p);proofs.append(p);rec_count+=len(rs)
assert not P.check_er_native(P.raw(D+[[(g,False)],[(outputs[0],True)]]),proofs[-1])
# Fixed literal ER certificate-bearing prior formula and canonical witness,
# actual OR output z (forced true) will equal g in the submitted w.
core=[[(0,True),(1,True)]]
body,drops,_,z=R.mk_alias(core,0);B=[c for i,c in enumerate(body) if i not in drops]
p,_,_=T.active_chain(B,body[drops[0]],4)
raw=N.encode_formula(S.frame(body,drops,[p]));key,d=S.normalize(raw)
assert d and N.raw_verify(key[1:],[1,0])
# The actual selected false retained clause at g=0 is precisely the
# active OR truth row with physical literals ¬w0,w1,z.
badcl=[(0,False),(1,True),(z,True)]
assert badcl in B
others=[zz for _,_,zz,_ in d[1][2] if zz!=z];assert others
fiber=[];qchecks=0;src=0;bad=0;outvec=[];challenge_seen=set()
for x in product((0,1),repeat=h):
    E=E0.copy()
    for pos,b in zip(positions,x):E[pos]=b
    dec=N.parse(E,5);assert dec is not None
    xx=tuple(E[pos] for pos in positions);assert xx==x
    a=list(xx)+[0]*(nextv-h)
    for i,j,k,t in gates:a[k]=t[2*a[i]+a[j]]
    a[w0]=1;a[w1]=0
    assert N.raw_verify(N.encode_formula(D),a);src+=1
    signs=tuple(a[v] for v in outputs);outvec.append(signs)
    current=N.encode_formula([[(j,not bool(b))] for j,b in enumerate(signs)])
    currentkey=G.normalize(current)[0]
    if not a[g]:
        assert all(a[i]==b for i,b in goals)
        assert currentkey==G.normalize(N.encode_formula([[(j,True)] for j in range(h)]))[0]
        fiber.append(x)
    w=R.lift(d,[1,0]);w[z]=a[g]
    if not a[g]:w[others[0]]^=x[0]
    assert N.raw_verify(key[1:],R.project(d,w))
    assert N.raw_verify(raw,w)==bool(a[g])
    if not a[g]:
        assert not any(w[i]==b for i,b in badcl);bad+=1;challenge_seen.add(tuple(w))
    # Genuine complete historical physical record on literal raw prior.
    qq,tab=dec;m=N.Machine(raw,5,qq,lambda s,u,v:tab[N.scan_index(s,u,v)])
    H=[Q.snap(m)];m.step();H.append(Q.snap(m));assert m.s==qq+1
    rec=Q.build(E,raw,H,3,None)
    ok=Q.check_q(E,Q.mark(raw),Q.mark([1]*3),Q.mark(w),rec,dec)
    assert ok== (not bool(a[g]));qchecks+=1
# On odd vectors, output values include every unit vector. Thus h functions
# linearly independent on the complete trial domain. Exact-output rank h;
# sufficient projection parity has rank 1, no AND charge and even fiber.
assert all(tuple(int(i==j) for i in range(h)) in outvec for j in range(h))
assert len(fiber)==2**(h-1) and any(any(x) for x in fiber) and len(challenge_seen)>1
print('actual private native rows',q,'bits',h,'source CNF clauses',len(D),'source guards',len(goals),'native ER records',rec_count)
print('source valuation checks',src,'actual prior Q',qchecks,'passing fiber',len(fiber),'false retained clause',bad,'distinct submitted words',len(challenge_seen),'full exact output rank',h,'projection rank',1,'raw prior bits',len(raw))

# A separate actual one-round losing restricted code family. All active bits
# determine the *retained canonical key*, so preserving it has singleton
# fiber despite a tiny checked proof of its necessary no-passage condition.
# Immediate native NO, submitted x satisfies exactly its corresponding
# h-unit formula. For any legal first-terminal reply, the checker could pass
# only if some coordinate of submitted x differed from that formula's sign.
# Literal source substitutes x for both sign and witness coordinate.
M=[]
for j in range(h):M.extend(G.gclauses(j,j,h+j,(0,1,1,0)))
M.append([(h+j,True) for j in range(h)])
E=P.ER(S.signed(M),2*h)
for j in range(h):E.rup((-(h+j+1),))
fin=E.rup(());rs,fin=P.expand(E,fin)
p=P.encode_proof(rs,fin);assert P.check_er_native(P.raw(M),p)
keys=set();loss=0
for x in product((0,1),repeat=h):
    E=E0.copy()
    for pos,b in zip(positions,x):E[pos]=b
    dec=N.parse(E,5);assert dec is not None
    F=N.encode_formula([[(j,bool(x[j]))] for j in range(h)])
    keys.add(G.normalize(F)[0]);assert N.raw_verify(F,x)
    qq,tab=dec;m=N.Machine(F,5,qq,lambda s,u,v:tab[N.scan_index(s,u,v)])
    H=[Q.snap(m)];m.step();H.append(Q.snap(m));assert m.s==qq+1
    rec=Q.build(E,F,H,1,None)
    assert not Q.check_q(E,Q.mark(F),Q.mark([1]),Q.mark(x),rec,dec);loss+=1
assert len(keys)==2**h
print('actual one-round restricted NO source',loss,'distinct retained keys',len(keys),
      'singleton key fiber',1,'necessary no-passage raw ER records',len(rs),'proof bits',len(p))
