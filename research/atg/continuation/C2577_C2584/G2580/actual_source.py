"""Fixed-h-bit radius-one rectangular CA, literal historical raw bit reader.
For h=1 the layout and toy rule match ROOT2567. h is a fixed constant
for an actual machine source, not an unbounded input to the complexity claim.
"""
from functools import lru_cache
def tri(x):return x*(x-1)//2
def sizes(m,T,C,h):
    A=(T+1)*C*h
    I=C*h
    R=1<<(3*h)
    P=I+T*C*h*R
    return A,I,R,P,3*h+1

def cbase(t,C,h):
    return h*(3*h+1)*t*C+h*C+3*tri(h)
def coff(j,C,h):
    return h*h*((j-1)%C+j+(j+1)%C)+h*j
def coff_sum(j,C,h): # 0<=j<C
    left=0 if j==0 else C-1+tri(j-1)
    return h*h*(left+tri(j)+j*(j+1)//2)+h*tri(j)

def local_index_sum(k,T,C,h):
    """Sum of zero-based variable indices of first k clauses in block x=0."""
    A,I,R,P,L=sizes(0,T,C,h)
    assert 0<=k<=P
    if k<=I:return L*tri(k)
    t,rem=divmod(k-I,C*h*R)
    j,rem=divmod(rem,h*R)
    r,p=divmod(rem,R)
    # t full transition rows
    base_sum=h*(3*h+1)*C*tri(t)+t*(h*C+3*tri(h))
    off_sum_all=(3*h*h+h)*tri(C)
    full=h*R*(C*base_sum+t*off_sum_all)+t*C*R*tri(h)
    # j full cells in partial row
    cells=h*R*(j*cbase(t,C,h)+coff_sum(j,C,h))+j*R*tri(h)
    # r output bits and p partial truth patterns
    outs=R*(r*(cbase(t,C,h)+coff(j,C,h))+tri(r))
    patterns=p*(cbase(t,C,h)+coff(j,C,h)+r)
    return L*tri(I)+full+cells+outs+patterns

def raw_prefix(k,m,T,C,h):
    """Exact bit position of first bit of clause k (marker if k=total)."""
    A,I,R,P,L=sizes(m,T,C,h)
    assert 0<=k<=(1<<m)*P
    x,r=divmod(k,P)
    s=x*local_index_sum(P,T,C,h)+L*A*P*tri(x)+L*A*x*r+local_index_sum(r,T,C,h)
    return (6+9*L)*k+3*s

def fixture_rule(bits,r,h):
    left,mid,right=bits[r],bits[h+r],bits[2*h+r]
    return (left and not mid)^right

def initial(x,bit,m,h):
    return bool((x>>bit)&1) if bit<m else False

def literal(m,T,C,h,k,slot,rule=fixture_rule,init=initial):
    A,I,R,P,L=sizes(m,T,C,h)
    x,r=divmod(k,P)
    if r<I:return (x*A+r,init(x,r,m,h))
    t,z=divmod(r-I,C*h*R);j,z=divmod(z,h*R);r,p=divmod(z,R)
    bits=[bool((p>>(3*h-1-i))&1) for i in range(3*h)]
    if slot==3*h:return (x*A+((t+1)*C+j)*h+r,rule(bits,r,h))
    nb,bit=divmod(slot,h);j2=(j+nb-1)%C
    return (x*A+(t*C+j2)*h+bit,not bits[slot])

def raw_bit(pos,m,T,C,h,rule=fixture_rule,init=initial):
    A,I,R,P,L=sizes(m,T,C,h);total=(1<<m)*P
    end=raw_prefix(total,m,T,C,h)
    if pos==end:return 1
    if not 0<=pos<end:return 0
    lo=0;hi=total
    while lo+1<hi:
        mid=(lo+hi)//2
        if raw_prefix(mid,m,T,C,h)<=pos:lo=mid
        else:hi=mid
    d=pos-raw_prefix(lo,m,T,C,h)
    if d<3:return 0
    d-=3
    for slot in range(L):
        v,sgn=literal(m,T,C,h,lo,slot,rule,init)
        length=3*v+9
        if d>=length:d-=length;continue
        tok,b=divmod(d,3)
        code=(2 if sgn else 3) if tok==0 else (5 if tok==v+2 else 4)
        return (code>>(2-b))&1
    assert 0<=d<3
    return (1>>(2-d))&1

def build(m,T,C,h,rule=fixture_rule,init=initial):
    A,I,R,P,L=sizes(m,T,C,h)
    return [[literal(m,T,C,h,k,s,rule,init) for s in range(L)] for k in range((1<<m)*P)]

def encode_raw(F):
    out=bytearray()
    for cl in F:
        out.extend((0,0,0))
        for v,s in cl:
            out.extend((0,1,0) if s else (0,1,1))
            out.extend(bytes((1,0,0))*(v+1))
            out.extend((1,0,1))
        out.extend((0,0,1))
    out.append(1)
    return bytes(out)

def direct(m,T,C,h,rule=fixture_rule,init=initial):
    A,I,R,P,L=sizes(m,T,C,h)
    w=[]
    for x in range(1<<m):
        prev=[init(x,j,m,h) for j in range(I)]
        w+=prev
        for t in range(T):
            nxt=[]
            for j in range(C):
                bits=[prev[((j+nb-1)%C)*h+bit] for nb in range(3) for bit in range(h)]
                nxt.extend(rule(bits,r,h) for r in range(h))
            prev=nxt;w+=prev
    return w

def sat(F,w):return all(any(w[v]==b for v,b in cl) for cl in F)
