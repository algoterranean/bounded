from random import Random
R=Random(1156)
# Abstract verifier controls: sizes are synthetic finite proof-length tables.
# Infinite proof length denotes a non-tautological formula.
def permit(l0,l1,selected,s,a):
    return selected is not None and all(x is None or x>(s+2)**a for x in (l0,l1))
checks=0
for _ in range(12000):
    x=R.choice([None,*range(1,200)])
    y=R.choice([None,*range(1,200)])
    if x is None and y is None: continue
    s=R.randrange(1,40)
    a=R.randrange(1,6)
    direct=any(v is not None and v<=(s+2)**a for v in (x,y))
    chosen=x if x is not None else y
    assert direct or permit(x,y,chosen,s,a)
    if permit(x,y,chosen,s,a+1):
        assert permit(x,y,chosen,s,a)
    if x is not None and x<=(s+2)**a or y is not None and y<=(s+2)**a:
        assert not permit(x,y,chosen,s,a)
    checks+=1
# First-extraction argument on finite trees with base-FDP bound.
def make(depth):
    if not depth or R.randrange(4)==0: return ('b',R.randrange(1,30))
    if R.randrange(2): return ('c',make(depth-1),make(depth-1))
    return ('e',make(depth-1),R.randrange(1,200),R.randrange(1,200))
def size(t):
    if t[0]=='b': return t[1]
    if t[0]=='c': return 1+size(t[1])+size(t[2])
    return 1+size(t[1])
def extra(t):
    if t[0]=='b':return False
    if t[0]=='c':return extra(t[1]) or extra(t[2])
    return True
def valid(t,a):
    if t[0]=='b': return True
    if t[0]=='c': return valid(t[1],a) and valid(t[2],a)
    p,x,y=t[1:]
    # Synthetic global FDP at base inputs: make one short disjunct.
    if not extra(p): x=min(x,(size(p)+2)**a)
    return valid(p,a) and permit(x,y,x,size(p),a)
trees=0
for _ in range(2000):
    t=make(R.randrange(1,7))
    a=R.randrange(1,5)
    if valid(t,a): assert not extra(t)
    trees+=1
print(f"guard/choice/monotonicity controls: {checks}; finite proof-tree controls: {trees}")
