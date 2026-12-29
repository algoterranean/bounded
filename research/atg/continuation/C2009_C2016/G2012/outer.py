"""Explicit FP outer framing of unchanged historical marked Q fields.
ROOT1264 allows standard FP tuple framing; this is a chosen realization,
not a claim that an older monolithic tuple bit codec has been discovered."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as P
N=P.N
def binary(w):return all(x in (0,1) for x in w)
def unmark(w):return P.unmark(w)
def mark(w):return P.mark(w)
def frame(w):
 assert binary(w)
 return bytearray(b'\x01')*len(w)+b'\x00'+bytearray(w)
def intbits(n):
 assert n>=0
 return bytearray(map(int,bin(n)[2:]))
def unpackint(w):
 if not w or (len(w)>1 and w[0]==0):return None
 return P.val(w)
def packet(c):
 fields=(intbits(c.t),bytearray([int(c.yes)]),c.trace,c.clock,c.assignment)
 z=bytearray()
 for w in fields:z.extend(frame(w))
 return mark(z)
def fields(z):
 payload=unmark(z)
 if payload is None:return None
 p=0;arr=[]
 for _ in range(5):
  a=p
  while p<len(payload) and payload[p]==1:p+=1
  if p==len(payload):return None
  length=p-a;p+=1
  if length>len(payload)-p:return None
  arr.append(payload[p:p+length]);p+=length
 if p!=len(payload):return None
 return arr
def val(F,w):
 a,b=unmark(F),unmark(w)
 return a is not None and b is not None and N.raw_verify(a,b)
def decode(E,F,u,z,parsed=None):
 if parsed is None:parsed=N.parse(E,5)
 d=unmark(u);f=unmark(F);r=fields(z)
 if parsed is None or d is None or not d or any(b!=1 for b in d) or f is None or r is None:return None
 t=unpackint(r[0])
 # A complete T+1 row trace physically entails at least T+1 bits.
 # Reject oversized binary T before multiplying any field dimensions.
 if t is None or t<1 or t>=len(r[2]) or len(r[1])!=1:return None
 q=parsed[0]
 return P.Certificate(q,N.width(q),len(f),t,len(d),bool(r[1][0]),*r[2:])
def qcheck(E,u,F,w,z,parsed=None):
 # All five arguments are actual finite bitwords; canonical number inputs
 # make the empty word the unmarked guard. Guard does not waive E/u legality.
 if not all(binary(x) for x in (E,u,F,w,z)):return False
 if parsed is None:parsed=N.parse(E,5)
 degree=unmark(u)
 if parsed is None or degree is None or not degree or any(b!=1 for b in degree):return False
 if unmark(F) is None:return True
 c=decode(E,F,u,z,parsed)
 return c is not None and P.check_q(E,F,u,w,c,parsed)
# Actual marker-preserving conversion into number representation:
# chronological bit i is coefficient of 2^i; every nonempty marked word
# ends at its unique highest one bit. 0 denotes [].
def wordnum(w):
 assert not w or unmark(w) is not None
 return sum((1<<i) for i,b in enumerate(w) if b)
def numword(n):
 assert n>=0
 return bytearray((n>>i)&1 for i in range(n.bit_length()))
def qnum(e,u,f,w,z):return qcheck(*(numword(n) for n in (e,u,f,w,z)))
def forward_challenge(F,K,w,f):
 # On actual legal F and proved witness-preserving K, if old challenge is
 # invalid, fixed unmarked dummy is guaranteed invalid for any marked K.
 # If valid, transform and CHECK genuine actual target Val.
 if not val(F,w):return bytearray()
 out=f(w)
 if not val(K,out):raise ValueError('false forward witness map')
 return out
def transported(E,u,F,w,z,H,v,K,rows,forward,backward,parsedE=None,parsedH=None):
 """Source-bound transport: E/F old wrapper, H/K target, z target packet.
    Target passing Q for transformed challenge required. Genuine E/F
    chronology supplied by actual pipeline replay, not invented history.
    Returns original old packet or fails, including NO on valid old w."""
 if parsedE is None:parsedE=N.parse(E,5)
 if parsedH is None:parsedH=N.parse(H,5)
 w2=forward_challenge(F,K,w,forward)
 if not qcheck(H,v,K,w2,z,parsedH):return None
 rec=decode(H,K,v,z,parsedH)
 if rec.yes:
  w1=backward(rec.assignment)
  if not val(F,w1):return None
 else:w1=mark(())
 if (rows[-1][1]==parsedE[0])!=rec.yes:return None
 new=P.build(E,unmark(F),rows,len(unmark(u)),unmark(w1))
 out=packet(new)
 if not qcheck(E,u,F,w,out,parsedE):return None
 return out
