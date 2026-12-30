from pathlib import Path
import itertools,runpy
v=runpy.run_path(str(Path(__file__).resolve().parents[2]/'C2137_C2144/ROOT2143/check.py'))
Q,raw=v['Q'],v['raw']
def bit(x,i):return (x>>i)&1
def append(z,b):return z+(b+1)*(1<<(z.bit_length()-1))
def count(y,m):
    z=0
    for i in range(y.bit_length()):
        z+=bit(m,i)
        assert z<=i+1
    return z
def gather(y,m,w):
    z=1
    for i in range(y.bit_length()):
        z=append(z,bit(w,i)) if bit(m,i) else z
        assert z<=(1<<(i+2))
    return z
def scatter(y,m,a):
    z=1
    for i in range(y.bit_length()):
        prev=0 if i==0 else 1<<(i-1)
        z=append(z,bit(m,i)*bit(a,count(prev,m)))
        assert z<=(1<<(i+2))
    return z
controls=0
for n in range(8):
    y=0 if n==0 else 1<<(n-1)
    for m in range(1<<n):
      for w in range(1<<n):
        wn=w+(1<<n)
        a=gather(y,m,wn)
        assert a.bit_length()==m.bit_count()+1
        exp=sum(bit(w,j)<<i for i,j in enumerate(k for k in range(n) if bit(m,k)))+(1<<m.bit_count())
        assert a==exp
        zz=scatter(y,m,a)
        assert zz==(w&m)+(1<<n) and gather(y,m,zz)==a
        controls+=1
print('exhaustive numeric marked gather/scatter controls',controls)
actual=0
for C in v['cases']:
 for rep in (1,3,8,32):
    F=v['inflate'](C,rep,5); K,names=v['core'](F)
    n=raw.width(raw.parse(F));y=0 if n==0 else 1<<(n-1)
    m=sum(1<<j for j in names)
    assert Q.wordnum(raw.mark([bit(m,i) for i in range(n)]))==(1<<n)+m
    for w in itertools.product((0,1),repeat=n):
        wm=raw.mark(w)
        if raw.verify(F,wm):
            a=gather(y,m,Q.wordnum(wm));assert Q.numword(a)==bytearray(v['proj'](F,K,names,wm));assert raw.verify(K,Q.numword(a))
            zz=scatter(y,m,a);assert Q.numword(zz)==bytearray(v['lift'](F,K,names,Q.numword(a)));assert raw.verify(F,Q.numword(zz))
            actual+=1
print('actual canonical raw witness projections and zero lifts',actual)
