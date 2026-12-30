from pathlib import Path
import sys,inspect
root=Path(__file__).resolve().parents[2]
p=root/'C2265_C2272/L2270/check.py';D={'__file__':str(p)}
exec(p.read_text().split('# The actual old Q NO state')[0],D)
Q,N,P,C,mark,receipt,check_resolution=map(D.get,('Q','N','P','C','mark','receipt','check_resolution'))
toy=D['D']
# Exact historical physical row layout, same local step/initial/payment
# checks as terminal trace, but require EVERY row live incl. final.
src=inspect.getsource(P.check_trace)
src=src.replace('def check_trace(', 'def check_live_trace(').replace('if t==T and s!=(q if yes else q+1):return False','if t==T and s>=q:return False')
env=dict(P.__dict__);exec(src,env);check_live_trace=env['check_live_trace']
def pack_live(E,F,rows):
 q=E.index(0);n=len(F);T=len(rows)-1
 assert q>=1 and T>=1
 out=bytearray()
 for i in range(q+2):out.extend(P.be(i,N.width(q)))
 for i,(t,s,h,H,C0) in enumerate(rows):
  assert i==t and 0<=s<q and len(H)==len(C0)==5
  out.extend(P.hot(q+2,s));out.extend(P.hot(n+2,h))
  for h0 in H:out.extend(P.hot(T+1,h0))
  for c in C0:
   d=dict(c);assert all(0<=j<=T and v in (1,2) for j,v in d.items())
   for j in range(T+1):out.extend(P.be(d.get(j,0),2))
 out.append(1);assert len(out)==P.shape(q,n,T)
 return out
def cap_equal(n,d,T):
 v=1
 for _ in range(d):v=min(T+1,(n+2)*v)
 return v==T
def word(tag,F=b'',z=b'',a=b''):
 return mark(b''.join(bytes(Q.frame(x)) for x in (bytes((tag&1,(tag>>1)&1)),F,z,a)))
# tag0 malformed E/u; tag1 timeout; tag2 false NO; tag3 false YES.
def bad(E,u,o):
 try:
  if not all(Q.binary(x) for x in (E,u,o)):return False
  p=Q.unmark(o)
  if p is None:return False
  fields=C.frames(p)
  if len(fields)!=4 or len(fields[0])!=2:return False
  tag=sum(x<<i for i,x in enumerate(fields[0]));F,z,a=fields[1:]
  ep=N.parse(E,5);d=Q.unmark(u)
  legal=ep is not None and d is not None and bool(d) and all(x==1 for x in d)
  if not legal:return tag==0 and not (F or z or a)
  if tag==0 or C.parsed(F) is None:return False
  raw=Q.unmark(F)
  if tag==1:
   f=C.frames(z)
   if a or len(f)!=2:return False
   t=Q.unpackint(f[0])
   if t is None or t<1 or t>=len(f[1]):return False
   if not cap_equal(len(raw),len(d),t):return False
   return check_live_trace(E,F,t,f[1],False,ep)
  rec=Q.decode(E,F,u,z,ep)
  if rec is None or not P.check_trace(E,F,rec.t,rec.trace,rec.yes,ep):return False
  if not P.check_clock(len(raw),rec.t,rec.d,rec.clock):return False
  if Q.unmark(rec.assignment) is None:return False
  if tag==2:return not rec.yes and Q.val(F,a)
  if tag==3:return rec.yes and check_resolution(F,a)
  return False
 except (ValueError,TypeError,IndexError,AssertionError,OverflowError):return False
def code(dest):
 E=N.serialize([N.Row(dest,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
 ep=N.parse(E,5);assert ep is not None
 return E,ep
EY,py=code(1);EN,pn=code(2);EL,pl=code(0);u=mark((1,))
def terminal(E,ep,F):
 M=N.Machine(Q.unmark(F),5,1,lambda s,a,w:ep[1][N.scan_index(s,a,w)])
 h=[P.snap(M)];M.step();h.append(P.snap(M))
 return bytes(Q.packet(P.build(E,Q.unmark(F),h,1,())))
falseNo=falseYes=flip=mutation=packbits=0
from itertools import product
for m in (1,2,3):
 for R in product((0,1),repeat=m):
  F,r=toy['prefix'](R);w=bytes(toy['extract'](F,r,0));F=bytes(F)
  assert Q.val(F,w)
  z=terminal(EN,pn,F);assert bad(EN,u,word(2,F,z,w));falseNo+=1;packbits+=len(z)
  assert not bad(EY,u,word(2,F,terminal(EY,py,F),w));flip+=1
  assert not bad(EN,u,word(2,F,z,b''));mutation+=1
  cs=tuple(C.parsed(F));U=mark(N.encode_formula(cs+(((1,1),),((1,0),))))
  proof=receipt([(0,len(cs)),(0,len(cs)+1),(1,0,1,1)])
  z=terminal(EY,py,U);assert bad(EY,u,word(3,U,z,proof));falseYes+=1;packbits+=len(z)
  assert not bad(EN,u,word(3,U,terminal(EN,pn,U),proof));flip+=1
  assert not bad(EY,u,word(3,U,z,b''));mutation+=1
# Actual still-live prefix through exactly inclusive finite clock.
F=mark(N.encode_formula((((0,1),),)));raw=Q.unmark(F);T=len(raw)+2
M=N.Machine(raw,5,1,lambda s,a,w:pl[1][N.scan_index(s,a,w)])
h=[P.snap(M)]
for _ in range(T):M.step();h.append(P.snap(M))
tr=pack_live(EL,raw,h);z=bytes(Q.frame(Q.intbits(T)))+bytes(Q.frame(tr))
assert bad(EL,u,word(1,F,z))
tr0=pack_live(EL,raw,h[:-1]);z0=bytes(Q.frame(Q.intbits(T-1)))+bytes(Q.frame(tr0))
assert not bad(EL,u,word(1,F,z0));mutation+=1
assert not bad(EY,u,word(1,F,z));flip+=1
assert bad(b'',u,word(0)) and bad(EY,b'',word(0))
assert not bad(EY,u,word(0));mutation+=1
print('actual false NO/YES bad certs',falseNo,falseYes,'physical terminal packet bits',packbits,'nominated flips/timeout-fast rejects',flip,'malformed/incorrect rejects',mutation)
print('actual live timeout inclusive steps',T,'prefix bits',len(tr),'earlier prefix and false table rejects')
