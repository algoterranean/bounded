from pathlib import Path
import sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def wrapped(E,s):
 W=N.Wrapper(E,s)
 return W,bytes(N.serialize(W.table(),W.q,5))
def extract(rec):
 # Actual final tape2 horizontal slice: layout after ordered states,
 # final row state/input/head vectors and two preceding work tape arrays.
 q,n,T=rec.q,rec.n,rec.t
 off=(q+2)*N.width(q)+T*(q+2+n+2+15*(T+1))+(q+2+n+2)+5*(T+1)+4*(T+1)
 a=[P.val(rec.trace[off+2*j:off+2*j+2]) for j in range(T+1)]
 assert a[0]==2
 stop=a.index(2,1)
 assert all(b in (0,1) for b in a[1:stop])
 return Q.mark(a[1:stop])
def run(E,s,F):
 W,E5=wrapped(E,s);ep=N.parse(E5,5);assert ep
 b=len(F)+2;B=b**s;d=2*s+10;u=Q.mark((1,)*d)
 M=N.Machine(F,5,W.q,lambda z,a,w:ep[1][N.scan_index(z,a,w)])
 rows=[P.snap(M)]
 while M.s<W.q:
  assert M.t<(7*s+8)*B+8*b+100
  M.step();rows.append(P.snap(M))
 assert M.t>=B and M.t<=b**d
 rec=P.build(E5,F,rows,d,())
 assert P.check_trace(E5,Q.mark(F),rec.t,rec.trace,rec.yes,ep)
 assert P.check_clock(len(F),rec.t,rec.d,rec.clock)
 if rec.yes:
  rec.assignment=extract(rec)
  assert Q.val(Q.mark(F),rec.assignment)
 return E5,u,rec,ep
def bad(E,s,F,w,rec,ep,E5):
 # exact falseNO certified failure (not full NO Q against valid challenge)
 return (not rec.yes and Q.val(Q.mark(F),w)
   and P.check_trace(E5,Q.mark(F),rec.t,rec.trace,False,ep)
   and P.check_clock(len(F),rec.t,2*s+10,rec.clock))
cases=[((),(),True),((),(1,),False),
       (N.encode_formula([[(0,1)]]),(1,),True),
       (N.encode_formula([[(0,1)]]),(0,),False),
       (N.encode_formula([[(0,0)]]),(0,),True),
       (N.encode_formula([[(0,0)]]),(1,),False),
       (N.encode_formula([[]]),(),False),
       ((1,0),(),False)]
yes=no=qbits=flips=0
for F,out,target in cases:
 E=N.constant_output(out);E5,u,r,ep=run(E,1,F);assert r.yes==target
 z=Q.packet(r);qbits+=len(z)
 good=Q.mark(()) if not target else r.assignment
 assert Q.qcheck(E5,u,Q.mark(F),b'',z,ep)
 if target:
  yes+=1;assert r.assignment==Q.mark(out)
  assert Q.qcheck(E5,u,Q.mark(F),good,z,ep)
 else:no+=1
 if F in (cases[2][0],cases[4][0]) and not target:
  w=Q.mark((1,) if F==cases[2][0] else (0,))
  assert bad(E,1,F,w,r,ep,E5)
  assert not Q.qcheck(E5,u,Q.mark(F),w,z,ep)
  E2=N.constant_output(Q.unmark(w));B,v,rr,pp=run(E2,1,F)
  assert rr.yes and Q.qcheck(B,v,Q.mark(F),w,Q.packet(rr),pp)
  assert not bad(E2,1,F,w,rr,pp,B)
  flips+=1;qbits+=len(Q.packet(rr))
# Exact carrier equality in clock prelude, for variable literal source s.
carriers=0
for s in range(1,9):
 E=N.constant_output(());W=N.Wrapper(E,s);F=()
 M=N.Machine(F,5,W.q,W.row)
 while M.s<W.clockQ:M.step()
 B=2**s
 assert M.t>=B
 assert all(M.tapes[3+s%2].get(j)==1 for j in range(1,B+1))
 assert M.tapes[3+s%2].get(B+1,0)==0
 carriers+=1
for b in range(2,40):
 for s in range(1,20):
  assert (7*s+8)*b**s+8*b+100<=b**(2*s+10)
print('actual wrapper YES',yes,'NO',no,'falseNO flips',flips,'full Q bits',qbits)
print('exact empty-raw exponential carrier prelude checks',carriers,'outer clock comparisons',38*19)
