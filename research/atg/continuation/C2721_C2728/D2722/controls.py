"""Literal packed-prefix controls for OWF-based external theorem.
Toy keyed recurrence is NOT a secure PRF and no cryptographic empirical claim.
"""
import itertools, random, sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"C2633_C2640"/"D2634"))
from compiler import DAG, pad, physical

def table_from_packed(n,g,c,length):
    """Independent packed numeric source, all rows computed in parallel."""
    w=(n+g).bit_length(); mask=(1<<w)-1; span=(1<<length)-1
    wires=[sum(1<<j for j in range(length) if (j>>i)&1) if i<(length-1).bit_length() else 0 for i in range(n)]
    for j in range(g):
        a=(c>>(2*w*j))&mask; b=(c>>(w*(2*j+1)))&mask
        wires.append(span ^ ((wires[a] if a<len(wires) else 0)&(wires[b] if b<len(wires) else 0)))
    return wires[-1]

def compile_keyed(n,g,key,q):
    # Toy nonlinear left-to-right update using actual legal NAND.
    d=DAG(n);zero,one=d.consts()
    state=[one if (key>>i)&1 else zero for i in range(5)]
    for j in range(q):
        a,b,c,e,f=state
        p=d.band(b,e)
        new=d.xor(d.xor(a,p),j)
        state=[b,c,e,f,new]
    target=d.xor(state[0],state[4])
    compact=len(d.rows)
    return pad(d,target,g),compact

def scalar_keyed(key,x,q):
    a=[(key>>i)&1 for i in range(5)]
    for j in range(q):a=a[1:]+[a[0]^(a[1]&a[3])^((x>>j)&1)]
    return a[0]^a[4]

def first_reply(n,g,key,keylen=5):
    d=DAG(n);zero,one=d.consts()
    assert zero==n+2 and one==n+1
    for i in range(keylen):
        p=zero if (key>>i)&1 else one
        d.nand(p,p)
    # All remaining rows emit zero regardless of input or key.
    while len(d.rows)<g: d.nand(one,one)
    return d.pack(g)
def decode_key(n,g,c,keylen=5):
    w=(n+g).bit_length();mask=(1<<w)-1
    return sum((1<<i) for i in range(keylen) if (c>>(w*2*(3+i)))&mask==n+2)

def validate(n,g,c):
    w=(n+g).bit_length();m=(1<<w)-1
    return c.bit_length()<=2*g*w and all(((c>>(w*2*j))&m)<n+j and ((c>>(w*(2*j+1)))&m)<n+j for j in range(g))

def main():
    n,g,length=32,256,8192
    assert length>2*g*(n+g).bit_length()
    q=(length-1).bit_length()
    keys=(0,1,2,4,7,11,16,23,31)
    rng=random.Random(2722); checks=0
    for key in keys:
        first=first_reply(n,g,key)
        assert validate(n,g,first) and table_from_packed(n,g,first,length)==0
        observed=decode_key(n,g,first)
        assert observed==key
        c,compact=compile_keyed(n,g,observed,q)
        assert validate(n,g,c)
        packed=table_from_packed(n,g,c,length)
        target=sum(scalar_keyed(key,j,q)<<j for j in range(length))
        assert packed==target
        js=[0,1,length-1]+[rng.randrange(length) for _ in range(12)]
        for j in js:
            assert physical(n,g,c,j)==((target>>j)&1)
            assert physical(n,g,first,j)==0
            checks+=1
    # Exhaustively count genuine tiny literal map on ALL codes, even malformed.
    n,g,length=5,1,8; width=2*g*(n+g).bit_length()
    image={table_from_packed(n,g,c,length) for c in range(1<<width)}
    legal={table_from_packed(n,g,c,length) for c in range(1<<width) if validate(n,g,c)}
    inverse={table_from_packed(n,g,c,length):c for c in range(1<<width)}
    for y in range(1<<length):
        candidate=inverse.get(y)
        accepted=candidate is not None and table_from_packed(n,g,candidate,length)==y
        assert accepted == (y in image)
    assert legal<=image and len(image)<=1<<width
    print("Toy keyed compiler: %d legal full packed prefixes, %d actual truth-value comparisons, %d scalar physical checks; %d compact gates/%d paid."%(len(keys),len(keys)*8192,checks,compact,256))
    print("Adaptive first zero replies: %d actual full zero prefixes (%d bit checks), %d scalar physical checks, %d exact selector keys recovered."%(len(keys),len(keys)*8192,checks,len(keys)))
    print("Exhaustive tiny native map: %d all codes, %d distinct all-code outputs, %d legal-code outputs, %d output-recognition checks."%(1<<width,len(image),len(legal),1<<length))
    print("PASS (toy arithmetic controls only; no PRF security experiment).")
if __name__=='__main__':main()
