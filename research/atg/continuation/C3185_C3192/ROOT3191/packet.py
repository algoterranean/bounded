from oddprime import Field as Fp2,family
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'G3188'))
import compiler3188 as C
from random import Random
F=Fp2(3);T,W,U,a,b,r,rows=family(F,1);n=13;k=14;meta={}
pkt=C.compile_ips(T,n,k,a,b,meta)
assert pkt
nv=3*n*k;N=len(T);G,f,d=C.parse(pkt,2*nv+N);F9=C.Field((1,0,1));Fext=C.Field(f)
x=[z for w in W for z in w]
e=C.equations(T,n,k,x,F9);assert not any(e[:N])and any(e[N:])
assert C.evalg(G,x+[0]*(N+nv),F9)==0 and C.evalg(G,x+e,F9)==1
rng=Random(3191);z=[rng.randrange(Fext.q)for _ in range(nv)]
point=C.trits(sum((C.digits(v,Fext.m)for v in z),()))+b'\1'
assert C.evalids_paid(C.trits(T)+b'\1',n,b'\1'*(k+1),pkt,point)
assert C.pack(G,f)==pkt
print('actual exact rank family F3/F9',n,k,'detector rank',r,'native packet',meta,'bits',len(pkt),'actual GF9 common zero, one paid large field evaluation and packet roundtrip PASS')
