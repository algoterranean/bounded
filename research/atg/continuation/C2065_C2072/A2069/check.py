import sys,itertools,importlib.util
from pathlib import Path
base=Path(__file__).resolve().parents[2];p=base/'C2049_C2056/A2053/check.py';s=importlib.util.spec_from_file_location('a2053',p);A=importlib.util.module_from_spec(s);sys.modules[s.name]=A;s.loader.exec_module(A)
T=A.T;N=T.N;Q=T.Q;P=T.P;raw=A.raw
S,q,rs=T.compile_source(('guard_start',),T.guard_step)
C=tuple(tuple((v,v%2) for v in pair) for pair in itertools.combinations(range(4),2));K,h,ok=T.src_run(S,N.encode_formula(C));assert ok
K=tuple(K);Fm=Q.mark(K);k=raw.mark(K)
st,_,rank,_=A.section(k,1);assert st=='reject'
good=T.forward(C,(0,1,0,1));bad0=T.forward(C,(0,)*4);bad1=T.forward(C,(1,)*4)
assert N.raw_verify(K,good) and not N.raw_verify(K,bad0) and not N.raw_verify(K,bad1)
def actual_menu(vals):
 for w in vals:
  if Q.val(Fm,Q.mark(w)):return w
 return None
def rows_for(always_yes):
 q=1 if always_yes else 2;rows=[]
 for s in range(q):
  for a,w in itertools.product(range(4),itertools.product(range(3),repeat=5)):
   if always_yes:dest=q;acts=tuple(w)+(1,)*6
   elif s==0:dest=1;acts=tuple(w)+(2,)+(1,)*5
   else:dest=q if a==3 else q+1;acts=tuple(w)+(1,)*6
   rows.append(N.Row(dest,acts))
 return q,tuple(rows)
def packet(E,q,rows,F,a):
 M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);tr=[P.snap(M)]
 while M.s<q:M.step();tr.append(P.snap(M))
 rec=P.build(E,F,tr,1,a);p=Q.packet(rec)
 return p,rec.yes,M.t
u=Q.mark((1,));w1=Q.mark(())
def R_yes(label):return good if label else bad0
first=actual_menu([()]+[R_yes(l) for l in (0,1)]);assert first==good
q,rows=rows_for(True);E=N.serialize(rows,q,5)
p,yes,t=packet(E,q,rows,K,first);assert yes and Q.qcheck(E,u,Fm,w1,p)
cert=Q.decode(E,Fm,u,p,N.parse(E,5));lab=int(not cert.yes)
w2=Q.mark(R_yes(lab));assert not Q.val(Fm,w2) and Q.qcheck(E,u,Fm,w2,p)
print('first pre-menu high rank',rank,'selected witness',len(first),'guarded source steps',len(h)-1,'full YES packet',len(p),'actual return label',lab,'repeat passes')
def R_no(label):return bad1 if label else bad0
assert actual_menu([()]+[R_no(l) for l in (0,1)]) is None
q,rows=rows_for(False);E=N.serialize(rows,q,5)
p1,yes,t1=packet(E,q,rows,K,());assert not yes and Q.qcheck(E,u,Fm,w1,p1)
F2=();Fm2=Q.mark(F2);p2,yes,t2=packet(E,q,rows,F2,());assert yes and Q.qcheck(E,u,Fm2,Q.mark(()),p2)
lab=(sum(p1)+sum(p2)+len(E))%2;w3=Q.mark(R_no(lab));assert not Q.val(Fm,w3) and Q.qcheck(E,u,Fm,w3,p1)
assert not Q.qcheck(E,u,Fm,Q.mark(good),p1)
print('first ambient SAT but safe NO',t1,'middle fresh YES',t2,'outer bits',len(p1),len(p2),'full-packet label',lab,'repeat passes; uncovered genuine witness rejects')
