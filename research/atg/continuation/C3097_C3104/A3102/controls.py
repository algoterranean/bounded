"""Actual low-affine-rank fallback with arbitrary-length paid history update,
same literal core header / compressed modular block as A3094."""
from pathlib import Path
base=Path(__file__).resolve().parents[2]
src=(base/'C3089_C3096/A3094/controls.py').read_text()
exec(compile(src[:src.index('def core(')],'compressed3094','exec'),globals())

def gaussian(cols):
    piv={}
    for v in cols:
        while v:
            i=v.bit_length()-1
            if i in piv:v^=piv[i]
            else:piv[i]=v;break
    return list(piv.values())
def xor_span(B):
    a=[0]
    for v in B:a += [x^v for x in a]
    return a

def family(m,force):
    # actual core with arbitrary remaining degree/clauses allowed; last bit
    # constrained to one in the SAT/no-coset case.
    n=2*m+5;half=m+1
    u=(1<<half)-1;v=u<<half
    C=N.encode_formula([[(n-1,force)],[(0,True),(half,True)]])
    # dense but dependent literal direction dictionary chosen by key shape
    cols=[u,v,u^v]*(m+3);basis=gaussian(cols);span=xor_span(basis)
    assert len(basis)==2 and len(set(span))==4
    offset=1<<(n-2)
    def sw(x):
        return ((x&u)<<half)|((x&v)>>half)|(x&~(u|v))
    def sh(x):return x^(v if x&1 else 0)
    # Maps are actual fixed linear maps (identity, coordinate swap,
    # shear), translated by an optional known direction.
    lin=[lambda x:x,sw,sh,sw]
    ks=[u,0,0,v]
    for f,k in zip(lin,ks):
        assert f(0)==0
        assert all(f(z) in span for z in basis)
        assert f(offset)^k^offset in span
    affine=[(lambda x,f=f,k=k:f(x)^k) for f,k in zip(lin,ks)]
    return C,n,basis,offset,affine

def scan(z,off,maps,basis,invalid=None):
    history=list(z.trace)+list(z.clock)+list(z.assignment)
    x=off;steps=0
    span=xor_span(basis)
    # Literal generator-side guard: verify the affine map on origin and
    # each direction (all maps below are syntactically affine).
    def certified(f):
        return (f(off)^off in span and
                all((f(v)^f(0)) in span for v in basis))
    assert all(certified(f) for f in maps)
    if invalid is not None:
        # Arbitrary computed affine map that fails the exact origin guard.
        assert not certified(invalid)
        return None,steps
    for j,b in enumerate(history):
        # Neither map-choice history nor post-update selector is exported;
        # the actual update may depend nonlinearly on previous state.
        prev=history[j-1] if j else 0
        choose=(int(b and prev)<<1)|int((x&1)^b)
        x=maps[choose](x);steps+=1
    return x,steps

first=N.encode_formula([[(0,True)]])
qs=checks=evals=updates=mapcert=rejected=0;maxraw=0;hits=[];miss=[];descs=set()
for m in (1,2):
    for q,sgn in ((1,True),(2,False),(3,True)):
        E=code(q,sgn);p=N.parse(E,5);z=packet(E,p,first,m,[1],sgn)
        assert Q.check_q(E,Q.mark(first),Q.mark([1]*m),Q.mark([0]),z,p);qs+=1
        D=descriptor(m,z);descs.add(D)
        C,n,basis,off,maps=family(m,q!=1);B,G,W,ok=block(m,D,C);F=graft(B,C)
        maxraw=max(maxraw,len(F));span=xor_span(basis)
        image=[off^a for a in span]
        assert all(f(x) in image for f in maps for x in image);mapcert+=len(maps)*len(image)
        # Actual generator-only enumerable image, no scan of history.
        menu=[G+bits(x,n) for x in image]
        flags=[N.raw_verify(F,a) for a in menu];evals+=len(flags)
        assert any(flags)==(q==1)
        (hits if any(flags) else miss).append((m,q))
        x,k=scan(z,off,maps,basis,(lambda y:y^(1<<(n-1))) if not sgn else None);updates+=k
        if x is None:
            rejected+=1;full=None
        else:
            assert x in image
            full=G+bits(x,n);assert full in menu
        # Actual arbitrary-core witness not necessarily in coset.
        a=[1]*n;a[-1]=int(q!=1)
        assert N.raw_verify(F,G+a);checks+=1
        assert N.raw_verify(F,W+a)==ok;checks+=1
        submitted=full if full is not None else W+a
        hv=N.raw_verify(F,submitted);checks+=1
        z2=packet(E,p,F,m,G+a,sgn)
        assert Q.check_q(E,Q.mark(F),Q.mark([1]*m),Q.mark(submitted),z2,p)==(sgn or not hv);qs+=1
print('native affine menu evaluations',evals,'actual adaptive updates',updates,
      'exact map/point tests',mapcert,'rejected affine updates',rejected,'native Q',qs,'raw Val checks',checks,
      'history descriptors',len(descs),'max raw',maxraw,'positive',hits,'SAT/no affine hit',miss)
