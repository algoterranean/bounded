"""Toy control of field-validity branching and disjoint leaf counting.
Not a computation of D or a verification of the probe-width assumption.
"""
from itertools import product
# q=4 permits destinations 0..5 of 3 bits; two two-bit action fields.
fields=[tuple(f'{i:03b}' for i in range(6)),('00','01','10'),('00','01','10')]
starts=[0,3,5]
words=[''.join(v) for v in product(*fields)]
# Query uses repeatedly and adaptively source bits, not all valid field values.
def flag(probe):
    a=probe(1)
    if a=='1':
        b=probe(0); c=probe(1)
        return b!=c
    b=probe(3); c=probe(4)
    return b==c and probe(6)=='0'
def options(p):
    return [[v for v in f if all(v[i-st]==b for i,b in p.items() if st<=i<st+len(v))] for st,f in zip(starts,fields)]
class Need(Exception): pass
def run(p):
    try:
        def probe(i):
            if i not in p: raise Need(i)
            return p[i]
        return flag(probe), None
    except Need as e: return None,e.args[0]
leaves=[]
def visit(p):
    value,i=run(p)
    if i is None:
        leaves.append((p,value)); return
    for b in '01':
        new={**p,i:b}
        if all(options(new)): visit(new)
visit({})
for t in range(8):
    for pfx_tuple in product('01',repeat=t):
        pfx=''.join(pfx_tuple)
        target=sum(w.startswith(pfx) and flag(w.__getitem__) for w in words)
        total=0
        for p,label in leaves:
            if not label or any(i<len(pfx) and pfx[i]!=b for i,b in p.items()): continue
            d={**p,**dict(enumerate(pfx))}
            n=1
            for f in options(d): n*=len(f)
            total+=n
        assert total==target
assert all(sum(all(w[i]==b for i,b in p.items()) for p,_ in leaves)==1 for w in words)
print(f'Z258 field branching: {len(words)} legal words, {len(leaves)} leaves, all 255 prefixes checked')
