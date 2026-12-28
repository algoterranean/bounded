from pathlib import Path
import importlib.util,sys,itertools,random
# HERE parent L1508 -> C1505_C1512 -> continuation
p=Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'/'affine_bank.py'
spec=importlib.util.spec_from_file_location('affine',p)
A=importlib.util.module_from_spec(spec);sys.modules[spec.name]=A;spec.loader.exec_module(A)
def construct(X,mask):
    body=[A.tag(x) for x in mask]+[A.DELIM]
    off=1;spans={}
    for j,F in enumerate(X):
        if not mask[j]:continue
        f=A.parse(F); n=A.width(f)
        spans[j]=(off,n)
        body += [tuple((off+i,s) for i,s in cl) for cl in f]
        if n:body.append(((off+n-1,0),(off+n-1,1)))
        off+=n
    return A.encode(tuple(body)),spans,off
def decode(X,F):
    f=A.parse(F)
    if f is None or len(f)<=len(X):return None
    mask=tuple(0 if t==A.TAG0 else 1 if t==A.TAG1 else -1 for t in f[:len(X)])
    if -1 in mask:return None
    return mask if construct(X,mask)[0]==F else None
def assemble(X,mask,bank):
    F,spans,n=construct(X,mask);bits=[0]*n
    for j,(off,k) in spans.items():
        assert A.verify(X[j],bank[j]);bits[off:off+k]=A.unmark(bank[j])
    return A.mark(bits)
def project(X,mask,j,w):
    F,spans,n=construct(X,mask)
    assert A.verify(F,w)
    off,k=spans[j];return A.mark(A.unmark(w)[off:off+k])
rng=random.Random(1508)
cases=proj=prefix=0
for m in range(1,6):
    for _ in range(30):
        X=[];bank=[]
        for j in range(m):
            n=rng.randrange(0,4);a=tuple(rng.randrange(2) for i in range(n))
            f=[] if n==0 else [((i,a[i]),) for i in range(n)] + [((0,0),(0,1))]*(j+1)
            X.append(A.encode(tuple(f)));bank.append(A.mark(a))
            assert A.verify(X[-1],bank[-1])
        words=set()
        for mask in itertools.product((0,1),repeat=m):
            F,spans,n=construct(X,mask)
            assert decode(X,F)==mask
            w=assemble(X,mask,bank)
            assert A.verify(F,w)
            for j in spans:
                assert A.verify(X[j],project(X,mask,j,w));proj+=1
            assert F not in words;words.add(F);cases+=1
            if mask==tuple(int(j<sum(mask)) for j in range(m)):prefix+=1
print('actual marked conjunction cases',cases,'checked projections',proj,'distinct prefix masks',prefix)
