"""Apply actual D3290 paired-dual projection inside arbitrary guarded C_partial.
No original SAT provenance; width-one embedding is canon3295.up/repeat_cp.
"""
from canon3295 import *
sys.path.insert(0,str(RDIR/'C3289_C3296/D3290'))
from project import some_projection,compact_verify_partial
from sumtrain import Train

def partial_local(F,w):
    inp=compact_parse(F,True);ws=W.parseframes(W.unmark(w),3)
    if inp is None or ws is None:return ()
    T,d,k,j=inp;ts=[parse_train(u,k,n,j,len(F))for n,u in zip(d,ws)]
    if any(z is None for z in ts):return ()
    try:fs=some_projection(T,d,k,j,ts)
    except ValueError:return ()
    return W.mark(P.pack(fs))

def partial_down(F,w,j):
    z=repad(F,j)
    if z is None:return ()
    dst,old,pad=z;n,k,m,c,T,*_=old
    C=compact_input(dst,j)
    g=partial_local(C,w)
    raw=W.unmark(g)
    if raw is None:return ()
    d=(n,)*3;n2=n if pad is None else pad.d[0]
    fs=P.unpack(raw,(n2,)*3)
    if pad is not None:fs,_=P.reverse(pad,fs,A.mul2,lambda _:1)
    return W.mark(P.pack(fs)) if P.check(T,d,fs,A.mul2) else ()

def controlled(terms,d,k,j):
    # Real D3290 active-layer term permutation conditioned on preceding term.
    tr=[]
    for h,n in enumerate(d):
        l0={(t,x):(terms[t][h][x]<<(t%2),)for t in range(k)for x in range(n)}
        l1={(t,x):(terms[t][h][x],terms[(t+1)%k][h][x])for t in range(k)for x in range(n)}
        tail=scalar_train(terms,h,j-2).layers if j>2 else []
        tr.append(Train((1,2)+(1,)*(j-1),1,1,[l0,l1]+tail))
    return tr

if __name__=='__main__':
    F,w=toy_base();j=3;C=to_compact(F,j)
    T,d,k,j=compact_parse(C,True)
    v=up(F,w,j);g=local_cp(C,v);fs=P.unpack(W.unmark(g),d)
    tr=controlled(fs,d,k,j);v2=compact_witness(tr,d,k,j)
    assert compact_verify_partial(C,v2,True)
    assert not compact_verify_width1(C,v2,True)
    g2=partial_local(C,v2);assert base_verify(from_compact(C),g2)
    w2=partial_down(F,v2,j);assert base_verify(F,w2)
    v3=repeat_cp(C,g2);assert compact_verify_width1(C,v3,True)
    cross=any(any(fs[t][h]) and any(fs[(t+1)%k][h]) and fs[t][h]!=fs[(t+1)%k][h]for h in range(3)for t in range(k))
    assert cross
    print('actual full growing guarded partial TT',d,k,j,'source base projection and repeated width1 accepted',2,'nonwidth1 verifier reject',1,'genuine shared permutation',int(cross))
