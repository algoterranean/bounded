from lazy import *
import inspect
from itertools import product
# Reuse exact previous final tape2 rectangle decoder and live-history
# construction (do not execute prior heavy fixtures).
p1=p/'C2281_C2288/L2286/check.py';env={'__file__':str(p1)}
exec(p1.read_text().split('cases=')[0],env);extract=env['extract']
p2=p/'C2273_C2280/L2278/check.py';env2={'__file__':str(p2)}
exec(p2.read_text().split('falseNo=falseYes')[0],env2)
pack_live,check_live_trace=env2['pack_live'],env2['check_live_trace']
cases=[((),(),True),((),(1,),False),
       (N.encode_formula([[(0,1)]]),(1,),True),
       (N.encode_formula([[(0,1)]]),(0,),False),
       (N.encode_formula([[(0,0)]]),(0,),True),
       (N.encode_formula([[(0,0)]]),(1,),False),
       (N.encode_formula([[]]),(),False),
       ((1,0),(),False)]
yes=no=flips=bits=0
for F,out,target in cases:
 E=N.constant_output(out);d=7
 status,e,ep,h=paid_run(E,F,d,400)
 assert status=='terminal'
 r=P.build(e,F,h,d,())
 assert r.yes==target
 if r.yes:
  yes+=1;r.assignment=extract(r);assert r.assignment==Q.mark(out)
 else:no+=1
 z=Q.packet(r);bits+=len(z)
 assert Q.qcheck(e,Q.mark((1,)*d),Q.mark(F),b'',z,ep)
 assert paid_run(E,F,d,r.t-1)[0]=='unpaid'
 assert paid_run(E,F,d,r.t)[0]=='terminal'
 if not target and len(F)==15:
  w=Q.mark((1-out[0],));assert Q.val(Q.mark(F),w)
  assert not Q.qcheck(e,Q.mark((1,)*d),Q.mark(F),w,z,ep)
  st,b,pp,hh=paid_run(N.constant_output(Q.unmark(w)),F,d,400)
  rr=P.build(b,F,hh,d,());rr.assignment=extract(rr)
  assert st=='terminal' and rr.yes and Q.qcheck(b,Q.mark((1,)*d),Q.mark(F),w,Q.packet(rr),pp)
  flips+=1;bits+=len(Q.packet(rr))
# Genuine source loops forever; lazy paid runner cannot confuse short fuel
# with inclusive clock. Test live rows on empty/malformed/ordinary raw.
loop=N.serialize([N.Row(0,(0,0,1,1,1,0))]*36,1,2)
tests=timedbits=0
for F,d in (((),1),((),4),((1,0),1),(cases[2][0],1)):
 cap=(len(F)+2)**d
 assert paid_run(loop,F,d,cap-1)[0]=='unpaid'
 st,e,ep,h=paid_run(loop,F,d,cap)
 assert st=='timeout' and len(h)==cap+1
 H=pack_live(e,F,h);timedbits+=len(H)
 assert check_live_trace(e,Q.mark(F),cap,H,False,ep)
 assert not check_live_trace(e,Q.mark(F),cap-1,H,False,ep)
 tests+=1
# Same legal source immediate NO: lazy paid length two on every raw,
# unlike old materialized clock. No claim this source is noBad.
E=N.constant_output((),False)
for F in ((),(0,)*20,cases[2][0]):
 for d in (1,8,64):
  st,e,ep,h=paid_run(E,F,d,2)
  assert st=='terminal' and len(h)==3 and h[-1][1]==ep[0]+1
for s in range(1,10):
 W=N.Wrapper(E,s);M=N.Machine((),5,W.q,W.row)
 while M.s<W.clockQ:M.step()
 assert M.t>=2**s
print('actual lazy YES',yes,'NO',no,'falseNO flips',flips,'complete Q bits',bits)
print('actual timeout full live records',tests,'bits',timedbits,'short fuel rejected, exact inclusive cap')
print('lazy constant2 steps across 9 inputs/degrees; actual old forced exponential prelude checks',9)
