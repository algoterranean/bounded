"""Find an invertible binary slice combination for an etale-minimal
concise tensor, even when the minimum extension degree is large."""
from profile import *
sys.path.insert(0,str(base/'C3161_C3168/G3164'))
from knownA3164 import compile_known_A,S

def choose_A(T,n):
    status,typ=profile(T,n)
    if status!='etale':return None
    M=slices(T,n);E=pair_basis(M,n);X=[a for a,b in E];Y=[b for a,b in E]
    # The F2 fixed algebra of Frobenius comprises precisely componentwise
    # scalar idempotents. Its basis can be found with one linear kernel.
    cols=[vectorize(add(mm(a,a),a),n)for a in X]
    F=ker(tr(cols,n*n),n)
    def combine(L,c):return tuple(xor(L[j][i]for j in range(n)if c>>j&1)for i in range(n))
    gx=splitting([combine(X,c)for c in F],n);gy=splitting([combine(Y,c)for c in F],n)
    assert gx is not None and gy is not None and gx.keys()==gy.keys()
    assert sorted(map(len,gx.values()))==list(typ[0])
    assert all(len(gx[k])==len(gy[k])for k in gx)
    u=xor(v[0]for v in gx.values());v=xor(v[0]for v in gy.values())
    # every nonzero vector in the field component is a cyclic generator.
    cols=[mv(B,v)for B in M];H=tr(cols,n);Hi=inv(H);assert Hi is not None
    coeff=mv(Hi,u)
    combo=[h for h in range(n)if coeff>>h&1]
    A=combine(M,coeff);assert inv(A) is not None
    return combo,A

def main():
    rng=Random(316709);ct=0;nsingle=0
    for ds in [(1,),(2,),(3,),(4,),(1,1),(1,2),(1,3),(2,3),(2,4),(3,4),(1,2,2,3)]:
        n=sum(ds)
        for i in range(3):
            T=conj_tensor(canonfields(ds),n,*(random_inv(n,rng)for _ in range(3)))
            c,A=choose_A(T,n);assert c and inv(A);ct+=1
            nsingle+=all(inv(B) is None for B in slices(T,n))
    print('actual binary invertible slice combinations without supplied extension factors',ct,'no individually invertible slice',nsingle)
    # run original proof compiler on examples not necessarily split over GF4.
    for ds in [(1,1),(3,),(1,3),(2,3)]:
        n=sum(ds);T=conj_tensor(canonfields(ds),n,*(random_inv(n,rng)for _ in range(3)))
        c,A=choose_A(T,n)
        result=compile_known_A(T,n,c)
        assert result
        if ds==(1,1):
            assert result[0]=='yes';print('actual no-input-witness binary factor n',n);continue
        assert result[0]=='no-idem';pkt=result[1];G,f,m,_=S.parse_packet(pkt,(n,)*3,n);nv,mon=S.R.dims_eq((n,)*3,n)
        for _ in range(3):
            xx=[rng.getrandbits(m)for j in range(nv)]
            assert S.P.evalg(G,xx+[0]*(len(T)+nv),f)==0
            assert S.P.evalg(G,xx+S.R.eval_p(T,mon,xx,f),f)==1
        print('actual no-input-witness original full IPS profile',ds,'paid bits',len(pkt),'gates',len(G),'actual field pairs',3,flush=True)
if __name__=='__main__':main()
