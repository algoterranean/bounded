from packet import *
pathG=base/'C2129_C2136/G2132/control.py'
gctx={'__file__':str(pathG),'__name__':'z2139_bit_compact'}
exec(pathG.read_text().split("P,q,R=S.compile_source")[0],gctx)
tests=[(1,[[(1,0)],[(1,1)]],0),(2,[[(1,0)],[(2,0)],[(3,1)]],1),(4,[[(1,0),(2,0)],[(1,0)],[(2,0)],[(4,0),(8,0)],[(4,0)],[(8,0)],[(5,1),(10,1)]],2)]
for n,C,t in tests:
 z,A,g,st=solve_moment(n,C,t);assert z=='no'
 p,q,stats,B,rows,G=prepare(A,g)
 print('actual signed packet',n,t,'old/new vars,old/extra/canonical clauses,rows,goal,width,cap',stats,
       'numeric payload bits',p[2].bit_length(),p[4].bit_length(),q[4].bit_length())
 if n<=2:
  statsG=gctx['direct'](B,rows,[g],p[-1])
  print('actual G2132 padded-wire compact',n,'new rows,calls,expanded,probes,charge',statsG)
 # Execute exact actual formed intrinsic evaluation only for a small
 # genuine receipt. Full degree-two packet uses universal reflection.
 if n==1:
  from pathlib import Path
  path=base/'C2033_C2040/G2036/replay_export.py';nd={'__file__':str(path),'__name__':'z2139_formed'}
  exec(path.read_text().split('codes=[parse')[0],nd)
  codes=[nd['parse'](l) for l in Path('/tmp/Z2139-codes.txt').read_text().splitlines()]
  ev=nd['ev'];assert ev(codes[6],p)==1 and ev(codes[7],q)==1
  bad=[list(x) for x in rows];bad[-1][2]=len(rows)-1
  assert ev(codes[6],p[:4]+(pack([x for r in bad for x in r],stats[-2]),p[-1]))==0
  assert ev(codes[7],q[:4]+(pack([G[0],1],stats[-2]),))==0
  print('actual intrinsic proofCode and goalCode accepted fresh-gate moment packet; two malformed rejected')
sys.path.insert(0,str(base/'C2121_C2128/Z2123'))
from syndrome_er import recognize
C=[[(3,0)],[(5,0)],[(6,1)]]
Raw=ER(3,C);n,C,A0=recognize(Raw.base,Raw.initial_width)
z,A,g,st=solve_moment(n,C,1,Araw=A0);assert z=='no' and A.P.base==Raw.base
p,q,stats,B,rows,G=prepare(A,g)
assert B[:len(Raw.base)]==[mask(c) for c in Raw.base]
print('metadata-free recognized raw original prefix exact, packed',stats)
