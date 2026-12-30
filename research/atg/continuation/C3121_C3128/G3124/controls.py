"""Exact ER-bearing alias, all-candidate retained gate-factorization controls."""
from pathlib import Path
import importlib.util,contextlib,io
from itertools import product
base=Path(__file__).resolve().parents[2]
sp=importlib.util.spec_from_file_location('er3116',base/'C3113_C3120/G3116/controls.py')
S=importlib.util.module_from_spec(sp)
with contextlib.redirect_stdout(io.StringIO()):sp.loader.exec_module(S)
R,G,N,Q,P=S.R,S.G,S.N,S.Q,S.P

def active_chain(B,C,k):
    F=S.signed(S.obligation(B,C));n=G.width(S.obligation(B,C))
    E=P.ER(F,n);t=E.And(-1,-2)
    nt=E.rup((-t,));x=E.rup((-1,));y=E.rup((-2,))
    ext=E.idx[tuple(sorted((t,1,2),key=lambda x:(abs(x),x)))]
    E.rec.append(['r',[t],[x,y,ext]]);tt=E.add((t,))
    E.rec.append(['r',[],[nt,tt]]);terminal=E.add(())
    rec,fin=P.expand(E,terminal)
    db=list(map(frozenset,F))
    for r in rec:
        if r[0]=='e':
            _,z,a,b=r;db.extend(map(frozenset,((-z,a),(-z,b),(z,-a,-b))))
        elif r[0]=='s':db.append(frozenset(r[4]))
        elif r[0]=='w':db.append(frozenset(r[2]))
        else:db.append(frozenset(r[1]))
    pos=db.index(frozenset((t,)));neg=db.index(frozenset((-t,)))
    def res(i,j,p,C):
        assert p in db[i] and -p in db[j]
        assert (db[i]-{p})|(db[j]-{-p})==frozenset(C)
        rec.append(['s',i,j,p,list(C)]);db.append(frozenset(C));return len(db)-1
    # All chain definitions and both signed units are used by later proof
    # lines; this is not merely an appended unreferenced padding record.
    for i in range(k):
        z=t+1;rec.append(['e',z,t,t]);r=len(db)
        db.extend(map(frozenset,((-z,t),(-z,t),(z,-t,-t))))
        pos=res(pos,r+2,t,(z,));neg=res(r,neg,t,(-z,));t=z
    fin=res(pos,neg,t,()) if k else fin
    p=P.encode_proof(rec,fin)
    assert P.check_er_native(P.raw(S.obligation(B,C)),p)
    return p,t,len(rec)

def predicate(d,key,w):
    n,g,_=d;n0,names,records,_=g
    if len(w)!=n:return False,'length'
    # No proof-extension coordinate occurs in w. Arbitrary unused raw
    # physical variables are omitted, not forced equal to our zero lift.
    a=[w[i] for i in names]
    if not N.raw_verify(key[1:],a):return False,'core'
    for i,j,z,t in records:
        if w[z]!=t[2*w[i]+w[j]]:return False,'gate'
    return True,'ok'

core=[[(0,True),(1,True)]];key0=S.normalize(N.encode_formula(core))[0]
# Fixed original body and physical variable width; arbitrary used fresh proof
# extensions alter only header bits and native input/trace length.
body,drops,_,z=R.mk_alias(core,0)
B=[c for i,c in enumerate(body) if i not in drops]
C=body[drops[0]]
aliases=[];checks=0;strict=0;bad=0;reasons={};maxproof=0
for k in (0,1,4,12):
    p,t,nrec=active_chain(B,C,k)
    raw=N.encode_formula(S.frame(body,drops,[p]));key,d=S.normalize(raw)
    assert key==key0 and d is not None and t>=d[0]
    assert d[0]==G.width(body)
    maxproof=max(maxproof,len(p));aliases.append((raw,key,d,t,nrec))
    for w0 in product(range(2),repeat=d[0]):
        w=list(w0);v,r=predicate(d,key,w)
        assert v==N.raw_verify(raw,w);checks+=1;reasons[r]=reasons.get(r,0)+1
        if not v and N.raw_verify(key[1:],R.project(d,w)):strict+=1
    for wrong in ([],[0]*(d[0]+1)):
        assert not predicate(d,key,wrong)[0] and not N.raw_verify(raw,wrong);checks+=1
    badraw=N.encode_formula(S.frame(body,drops,[p[:-1]]))
    assert S.normalize(badraw)[1] is None;bad+=1
assert len(set(len(x[0]) for x in aliases))==len(aliases)
assert all(x[2][0]==aliases[0][2][0] for x in aliases)
# Distinct literal complete physical Q packets at fixed canonical summary.
qs=[]
for raw,key,d,t,nrec in (aliases[0],aliases[2]):
    w=R.lift(d,[1,0]);assert predicate(d,key,w)[0]
    qs.append(R.packet(raw,w))
assert qs[0].trace!=qs[1].trace
print('actual ER alias active chains',len(aliases),'records',[a[-1] for a in aliases],
      'physical width',aliases[0][2][0],'max proof variable',aliases[-1][-2],
      'raw lengths',[len(a[0]) for a in aliases],'max proof bits',maxproof)
print('all-candidate retained factor checks',checks,'reasons',reasons,
      'bad with valid canonical projection',strict,'truncated rejects',bad,
      'complete original Q',len(qs))
