from pathlib import Path
from itertools import product
import random
p=(Path(__file__).resolve().parents[2]/'C2233_C2240/A2237/check.py').resolve();D={'__file__':str(p)};exec(p.read_text().split('rng=random.Random(2237)')[0],D);globals().update({k:v for k,v in D.items() if k not in ('__file__','__builtins__')})
def flat(b,x):return sum(v<<(k*b) for k,v in enumerate(x))
def comp(b,x,k):return x>>(b*k)&((1<<b)-1)
def check(b,bank,C,S,c,j,slots):
 if min(b,C,c)<1 or not S or not bank or not 0<=j<len(bank):return None
 d=len(S[0]);R=bank[j];lim=1<<b
 if d<1 or not R or any(len(s)!=d or any(not 0<=x<lim for x in s) for s in S):return None
 if any(not 0<=x<lim for r in bank for x in r):return None
 if not slots or len(set(slots))!=len(slots) or len(slots)>C//c:return None
 if any(not 0<=k<d or not 0<=delta<lim for k,delta in slots):return None
 table={}
 for l,(k,delta) in enumerate(slots):
  for h,s in enumerate(S):table.setdefault(s[k]^delta,(l,k,h))
 if any(r not in table for r in R):return None
 return table
def decode(b,bank,C,S,c,j,slots,F,A,w):
 table=check(b,bank,C,S,c,j,slots);assert table is not None
 d=len(S[0]);B=b*d;Sf=[flat(b,s) for s in S];R=bank[j]
 assert F==left(make(B,Sf,c)) and A==make(b,R,C) and Q.val(F,w)
 z,ans=unpack(B,Sf,c,mark(raw.unmark(w)[1:]))
 pads=[comp(b,v,k)^delta for k,delta in slots for v in z];out=[]
 for r in R:
  l,k,h=table[r];i,p=ans[h];out.append((l*c+i,comp(b,p,k)))
 ww=pack(b,R,C,pads,out);assert Q.val(A,ww);return j,ww
rng=random.Random(2261);n=reject=largest=0
for b,c,L in ((3,1,3),(3,2,3),(4,1,5)):
 S=[(i,i+L) for i in range(L)];slots=[(0,0),(1,0)];C=2*c;R=list(range(2*L))
 bank=[list(reversed(R)),list(R),[(1<<b)-1]];j=1
 F=left(make(2*b,[flat(b,s) for s in S],c));A=make(b,R,C)
 assert check(b,bank,C,S,c,j,slots) is not None
 assert check(b,bank,C,S,c,j,slots[:1]) is None;reject+=1
 assert check(b,bank,C-1,S,c,j,slots) is None;reject+=1
 assert check(b,bank,C,S,c,2,slots) is None;reject+=1
 for _ in range(4):
  z=[rng.randrange(1<<(2*b)) for _ in range(c)];idx=[rng.randrange(c) for _ in S]
  Sf=[flat(b,s) for s in S];w=pack(2*b,Sf,c,z,[(i,s^z[i]) for s,i in zip(Sf,idx)])
  k,ww=decode(b,bank,C,S,c,j,slots,F,A,mark((0,)+raw.unmark(w)));assert k==j;n+=1
 largest=max(largest,len(A),len(F))
print('actual bank ordinary-response projections',n,'transports',reject,'rejects','max bits',largest)
def shift(C,k):return tuple(tuple((i+k,b) for i,b in c) for c in C)
def orF(F,G):
 return enc((((0,0),(0,1)),)+tuple(((0,1),)+c for c in shift(dec(F),1))+tuple(((0,0),)+c for c in shift(dec(G),1+width(F))))
R=[(0,1,2),(3,4,5)];A=[make(3,list(r),1) for r in R];O=orF(*A);n=0
for j in (0,1):
 for z in range(8):
  w=pack(3,list(R[j]),1,[z],[(0,r^z) for r in R[j]])
  xx=[0]*(width(A[0])+width(A[1]));off=0 if j==0 else width(A[0]);xx[off:off+width(A[j])]=raw.unmark(w)
  full=mark((j,)+tuple(xx));assert Q.val(O,full)
  x=raw.unmark(full);k=x[0];off=1 if k==0 else 1+width(A[0]);ans=mark(x[off:off+width(A[k])])
  assert k==j and Q.val(A[k],ans);n+=1
print('mixed-bank raw OR projections',n)
