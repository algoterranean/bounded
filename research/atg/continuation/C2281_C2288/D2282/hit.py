"""Explicit deterministic affine hitting tapes over GF(2^k)."""
def rem(f,g):
    while f and f.bit_length()>=g.bit_length():
        f ^= g << (f.bit_length()-g.bit_length())
    return f
def irred(k):
    # Enumerating all monic factors up to floor(k/2) is polynomial in
    # field cardinal q=2^k, which is paid polynomial in actual m.
    for p in range((1<<k)|1,1<<(k+1),2):
        if all(rem(p,g) for d in range(1,k//2+1)
               for g in range(1<<d,1<<(d+1))):
            return p
    raise AssertionError("no irreducible")
def mul(a,b,k,p):
    x=0
    while b:
        if b&1:x^=a
        b>>=1;a<<=1
        if a>>k:a^=p
    return x
def tapes(m,s):
    if m==0:return [()]
    k=max(1,((m+1)*(1<<s)).bit_length())
    q=1<<k;p=irred(k)
    # Nonzero F2-linear functional = bit 0. Compute coefficient mask
    # for each multiplication map y↦ell(p_i*y) once.
    masks=[sum((mul(a,1<<j,k,p)&1)<<j for j in range(k)) for a in range(q)]
    out=set()
    for x in range(q):
        powers=[];a=1
        for i in range(m):powers.append(masks[a]);a=mul(a,x,k,p)
        for y in range(q):
            out.add(tuple((b&y).bit_count()&1 for b in powers))
    # Multiplicities are not retained: hitting only needs support.
    return sorted(out)
def weighted_tapes(m,s):
    # For exact character-bias diagnostics preserve original uniform
    # x,y multiplicities, unlike the hit-only support above.
    k=max(1,((m+1)*(1<<s)).bit_length());q=1<<k;p=irred(k)
    masks=[sum((mul(a,1<<j,k,p)&1)<<j for j in range(k)) for a in range(q)]
    out=[]
    for x in range(q):
        powers=[];a=1
        for i in range(m):powers.append(masks[a]);a=mul(a,x,k,p)
        out.extend(tuple((b&y).bit_count()&1 for b in powers) for y in range(q))
    return out,q
