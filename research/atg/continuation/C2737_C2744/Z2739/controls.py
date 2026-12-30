"""Finite ordinary bitlength/paid-window checks, not model consistency."""
def dlog(x): return x.bit_length().bit_length()
markers = 0
for n in range(1,15):
    x = 1 << ((1 << (n-1))-1)
    assert dlog(x) == n
    markers += 1
assert dlog(0) == 0
markers += 1
poly = 0
for n in range(0,80):
    x = (1<<n)-1
    for d in range(0,7):
        cap = (x.bit_length()+2)**d
        for y_len in set([0,max(0,cap-1),cap]):
            # Only bit length of y is needed, including huge virtual y.
            assert y_len.bit_length() <= d*(dlog(x)+1)+1
            poly += 1
receipt = 0
for n in range(0,40):
    for c in range(0,6):
        for b in range(0,6):
            cap = 1 << (c*n+b)
            assert cap.bit_length() == c*n+b+1
            receipt += 1
def good(n):
    a=4
    while a<=n:
        if n<=a*a:return True
        a=a**4
    return False
linear=0
for a in (4,256,256**4):
    for C in range(1,min(a,50)+1):
        assert C*a<=a*a and good(a) and good(C*a)
        linear+=1
cube=0
for a in (4,256,256**4):
    bad=a*a+1
    assert not good(bad)
    for b in sorted(set([a,a+1,min(a*a,a+123),a*a])):
        assert good(b) and b<=bad<=(b+2)**3
        cube+=1
pow_checks=0
for a in range(4,101):
    for k in range(1,8):
        for C in range(1,a+2):
            assert C*(a+2)**k < (a+2)**(k+1)
            pow_checks+=1
print("exact ordinary double-length markers",markers)
print("polynomial length-bound checks",poly)
print("exponential physical length cap checks",receipt)
print("good linear window containment",linear,"adjacent bad cube",cube)
print("finite power gap inequalities",pow_checks)
