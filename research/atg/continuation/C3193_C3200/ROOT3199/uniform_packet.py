from pathlib import Path
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3185_C3192/ROOT3191'))
from oddprime import Field as Fp2,family
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'G3196'))
import primeips3196 as C
from random import Random
from two_family import family2
from tight3196 import compile_tight_paid
def run(p):
 n=3*p+4;k=n+1;meta={}
 if p==2:T,W,a,b,r=family2(1);mod2=(1,1,1);compiler=compile_tight_paid
 else:
  F=Fp2(p);T,W,U,a,b,r,rows=family(F,1);mod2=((-F.ns)%p,0,1);compiler=C.compile_paid
 print('compile start',p,n,k,flush=True)
 pkt=compiler(C.encode_digits(T,p)+b'\1',n,b'\1'*(p+1),b'\1'*(k+1),C.encode_digits(a,p)+b'\1',C.encode_digits(b,p)+b'\1',meta);assert pkt
 nv=3*n*k;N=len(T);G,f,d=C.parse(pkt,2*nv+N,p,n);Fext=C.Field(p,f);Fext2=C.Field(p,mod2)
 x=[z for w in W for z in w]
 e=C.equations(T,n,k,x,Fext2);assert not any(e[:N])and any(e[N:])
 assert C.evalg(G,x+[0]*(N+nv),Fext2)==0 and C.evalg(G,x+e,Fext2)==1
 print('actual extension common zero, uniform packet compiled',p,n,k,r,meta,'bits',len(pkt),flush=True)
 rng=Random(3199+p);z=[rng.randrange(Fext.q)for _ in range(nv)]
 point=C.encode_digits(sum((C.digits(v,Fext.m,p)for v in z),()),p)+b'\1'
 assert C.evalids_paid(C.encode_digits(T,p)+b'\1',n,b'\1'*(p+1),b'\1'*(k+1),pkt,point)
 assert C.pack(G,f,p)==pkt
 print('actual uniform paid point and packet roundtrip PASS',p,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
