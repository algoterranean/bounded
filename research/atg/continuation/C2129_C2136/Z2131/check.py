from moment_er import *
C=[[(1,0)],[(2,0)],[(3,1)]]
z,A,r,st=solve_moment(2,C,1);assert z=='no';A.check_defs(True);print('triangle',len(A.P.lines),st)
C=[[(1,0),(2,0)],[(1,0)],[(2,0)],[(4,0),(8,0)],[(4,0)],[(8,0)],[(5,1),(10,1)]]
for t in (1,2):
 z,A,r,st=solve_moment(4,C,t);assert z==('unknown' if t==1 else 'no');A.check_defs(True);print('strict degree',t,z,len(A.P.lines),st)
from random import Random
rng=Random(2131)
counts={}
for k in range(60):
 n=rng.randrange(1,5);C=[[(rng.randrange(1<<n),rng.randrange(2)) for _ in range(rng.randrange(0,4))] for _ in range(rng.randrange(1,6))]
 truth=any(all(any((x&v).bit_count()%2==b for v,b in c) for c in C) for x in range(1<<n))
 for t in (1,2):
  z,A,r,st=solve_moment(n,C,t)
  A.check_defs(True)
  assert z!='no' or not truth
  if st['defect']<=t:assert (z=='no')==(not truth)
  counts[t,z]=counts.get((t,z),0)+1
print('random degree certificates',counts)
sys.path.insert(0,str(base/'C2121_C2128/Z2123'))
from syndrome_er import recognize
C=[[(3,0)],[(5,0)],[(6,1)]]
B=ER(3,C);got=recognize(B.base,B.initial_width);assert got is not None
n,C,Araw=got
z,A,r,st=solve_moment(n,C,1,Araw=Araw);assert z=='no' and A.P.base==B.base
A.check_defs(True)
print('raw-only recognized moment proof',len(B.base),len(A.P.lines),st)
