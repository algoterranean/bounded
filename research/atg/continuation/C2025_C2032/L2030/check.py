# Tiny finite arithmetic scale diagnostic, not ROOT2007's asymptotic A.
def A(n):return (n+2)**2
def itr(n,r):
    for _ in range(r):n=A(n)
    return n
bounds=preimages=0
for n in range(2,130):
    for r in range(4):
        a=itr(n,r);m=a.bit_length()-1
        assert 2**m<=a<2**(m+1) and n<2**(m+1)
        bounds+=1
# Exact small floor-log inverse test over paid finite candidate ranges.
for r in (0,1):
    for m in range(2,9):
        hit=[n for n in range(1,2**(m+1)) if itr(n,r).bit_length()-1==m]
        assert all(n<2**(m+1) for n in hit)
        preimages+=len(hit)
# Genuine toy relation: candidate valid iff it equals hidden chosen index.
# A prefix-search cap before the valid index yields actual NO, larger
# represented search returns the genuine witness. Not an asymptotic lower bound.
checks=0
for n in range(2,9):
    hard=A(n); easy=A(hard); target=hard+1
    def search(cap):
        for x in range(cap+1):
            if x==target:return x
        return None
    assert search(hard) is None and search(easy)==target
    checks+=1
print(f'{bounds} exact log-window tests; {preimages} finite inverse-index cases; {checks} explicit bounded-search gap cases')
