"""Actual Q history-size self-reference, one-key code-inspection cycle, compact used-row signature."""
from pathlib import Path
from itertools import product
from math import prod
import random
C=Path(__file__).resolve().parents[2]
p=C/'C2273_C2280/ROOT2279/control.py';env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2279)')[0],env)
Q,N,P,compile_trie,run=map(env.get,('Q','N','P','compile_trie','run'))

def bitpack(E,F,rs,q,w,challenge=()):
 h=run(F,q,rs);r=P.build(E,F,h,1,w);z=Q.packet(r)
 ok=Q.qcheck(E,Q.mark((1,)),Q.mark(F),Q.mark(challenge),z,(q,rs))
 assert ok==((h[-1][1]==q and w is not None and N.raw_verify(F,w)) or (h[-1][1]==q+1 and not N.raw_verify(F,challenge)))
 return h,z,ok

# Two fixed legal same-length true keys. Query reads actual transition
# code by simulating fixed F0 and selects an oppositely labeled positive key.
F0=tuple(N.encode_formula((((0,0),),)))
F1=tuple(N.encode_formula((((0,1),),)))
F=(F0,F1);w=((0,),(1,))
cycles=0;packed=0
i=0
for step in range(6):
 E,q,rs=compile_trie({F[i]:w[i]},0)
 # This is a fixed FP formula generator phi(E), with no self oracle.
 # Both possible F0,F1 have standard size. Actual run is at most 17 steps.
 h0,z0,ok0=bitpack(E,F0,rs,q,w[0] if i==0 else None,())
 target=1 if h0[-1][1]==q else 0
 assert target==1-i
 h,z,ok=bitpack(E,F[target],rs,q,None,w[target]);assert not ok
 assert Q.qcheck(E,Q.mark((1,)),Q.mark(F[target]),Q.mark(()),z,(q,rs))
 assert N.raw_verify(F[target],w[target])
 packed+=len(z0)+len(z);cycles+=1;i=target
print('actual code-inspecting one-key promotion oscillations',cycles,'full native packet bits',packed,flush=True)
# Not an inconsistency of arbitrary code: both-key completion succeeds.
E,q,rs=compile_trie(dict(zip(F,w)))
for i in range(2):
 h,z,ok=bitpack(E,F[i],rs,q,w[i],w[i]);assert ok
print('both-key genuine completion PASS',flush=True)

# Compact extraction of actual chronological used-row records. The binary
# tuple includes q, fixed input, time, actual transition row and scan tuple.
# Exact full old Q is reconstructed (no omitted padding/clock changes).
def signature(E,F,h,rs,q,w):
 steps=[]
 for pre,post in zip(h,h[1:]):
  t,s,head,H,C=pre
  a=N.read_input(F,head)
  z=tuple(dict(C[j]).get(H[j],0)for j in range(5))
  row=rs[N.scan_index(s,a,z)]
  steps.append((s,a,z,row.dest,row.actions));assert P.step(pre,row,F)==post
 # All components explicit: widths bounded by log(q) and T.
 return (q,F,w,tuple(steps))
def restore(sig):
 q,F,w,steps=sig
 rows=[(0,0,0,(0,)*5,((),)*5)]
 for s,a,z,dest,act in steps:
  pre=rows[-1];assert s==pre[1] and a==N.read_input(F,pre[2])
  assert z==tuple(dict(pre[4][j]).get(pre[3][j],0)for j in range(5))
  rows.append(P.step(pre,N.Row(dest,act),F))
 return rows
# Size estimate for explicit self-delimiting bitword representation:
# unary/binary framing per field; q/state names binary; constant scan/actions.
# formula and w are marked payload fields. Global step count charged.
def signature_bits(sig):
 q,F,w,steps=sig; b=(q+1).bit_length()
 return 2*b+1+2*len(F)+1+2*len(w)+1+(2*len(steps).bit_length()+1)+len(steps)*(4*b+48)

for junk in (0,20,80):
 E,q,rs=compile_trie({F1:w[1]},junk)
 h,z,ok=bitpack(E,F1,rs,q,w[1],w[1]);assert ok
 sig=signature(E,F1,h,rs,q,w[1]);hh=restore(sig);assert hh==h
 zz=Q.packet(P.build(E,F1,hh,1,w[1]));assert zz==z
 T=len(hh)-1
 exact_shape=(q+2)*N.width(q)+(T+1)*(q+2+len(F1)+2+15*(T+1))+1
 exact_packet=2*(T.bit_length()+1+exact_shape+2*(T+1)+1+len(w[1])+1)+6
 assert len(z)==exact_packet

 # Real history-only formula generator: packet length -> repetitions.
 # Fixed width, genuinely satisfiable and all prefixes > q.
 H=tuple(N.encode_formula(tuple((((0,1),(0,0)),) * (q+1))))
 assert len(H)>q and N.raw_verify(H,(0,))
 h2,z2,ok2=bitpack(E,H,rs,q,None,(0,));assert not ok2
 assert Q.qcheck(E,Q.mark((1,)),Q.mark(H),Q.mark(()),z2,(q,rs))
 # Full literal packet length also gives valid FP output; first-terminal
 # direct run confirms rejected despite actual satisfying witness.
 HH=tuple(N.encode_formula(tuple((((0,1),(0,0)),) * len(z))))
 assert len(z)>=q+2 and len(HH)>q and N.raw_verify(HH,(0,))
 hh2=run(HH,q,rs);assert hh2[-1][1]==q+1
 print('actual no-fit q',q,'first old Q bits',len(z),'compact paid signature bound bits',signature_bits(sig),'q-based raw bits',len(H),'packet-length-based raw bits',len(HH),'q-based full NO packet bits',len(z2),flush=True)
print('actual no-fit raw keys and genuine compact old-history restoration PASS',flush=True)
