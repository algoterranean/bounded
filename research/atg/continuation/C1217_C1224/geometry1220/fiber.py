'''Sound GF(2) affine outer cover of key-conditioned Boolean circuit outputs.
Not an implementation of the full native KPT proof extractor.
'''
from dataclasses import dataclass

@dataclass(frozen=True)
class Form:
    c: int
    a: int
    def __xor__(self, other):
        return Form(self.c ^ other.c, self.a ^ other.a)
    def val(self, z: int):
        return self.c ^ ((self.a & z).bit_count() & 1)

class Circuit:
    def __init__(self, inputs):
        self.inputs = inputs
        self.gates = [('input', i) for i in range(inputs)]
    def add(self, op, *args):
        i = len(self.gates); self.gates.append((op, *args)); return i
    def evaluate(self, x):
        a = []
        for g in self.gates:
            op, *i = g
            if op == 'input': out = (x >> i[0]) & 1
            elif op == 'const': out = i[0]
            elif op == 'not': out = 1 ^ a[i[0]]
            elif op == 'xor': out = a[i[0]] ^ a[i[1]]
            elif op == 'and': out = a[i[0]] & a[i[1]]
            else: raise ValueError(g)
            a.append(out)
        return a
    def abstract(self):
        a = []; variables = self.inputs
        for g in self.gates:
            op, *i = g
            if op == 'input': out = Form(0, 1 << i[0])
            elif op == 'const': out = Form(i[0], 0)
            elif op == 'not': out = Form(1,0) ^ a[i[0]]
            elif op == 'xor': out = a[i[0]] ^ a[i[1]]
            elif op == 'and':
                p,q = (a[j] for j in i)
                if not p.a: out = q if p.c else p
                elif not q.a: out = p if q.c else q
                elif p == q: out = p
                elif p == (q ^ Form(1,0)): out = Form(0,0)
                else:
                    # New independent symbol. Retain correlations among fanout
                    # from this gate, but never assume a false AND equation.
                    out = Form(0,1 << variables); variables += 1
            else: raise ValueError(g)
            a.append(out)
        return a, variables

def echelon(rows):
    pivots = {}
    for mask, rhs in rows:
        while mask:
            p = mask.bit_length()-1
            if p not in pivots:
                pivots[p] = (mask,rhs); break
            v,b = pivots[p]
            mask ^= v; rhs ^= b
        else:
            if rhs: return None
    return pivots

def solve(pivots, free=0, homogeneous=False):
    z = free
    for p,(mask,rhs) in sorted(pivots.items()):
        b = (0 if homogeneous else rhs) ^ ((mask & z).bit_count() & 1)
        z |= b << p
    return z

def vector_basis(values):
    piv = {}
    for x in values:
        while x:
            p=x.bit_length()-1
            if p not in piv: piv[p]=x; break
            x ^= piv[p]
    return tuple(piv.values())

def conditional_chart(circuit, key_wires, key, witness_wires):
    forms,n = circuit.abstract()
    piv = echelon((forms[i].a, forms[i].c ^ ((key >> j)&1))
                  for j,i in enumerate(key_wires))
    if piv is None: return None
    w = [forms[i] for i in witness_wires]
    pack = lambda bits: sum(b<<j for j,b in enumerate(bits))
    z = solve(piv)
    base = pack(f.val(z) for f in w)
    dirs = []
    for i in range(n):
        if i not in piv:
            z = solve(piv,1<<i,True)
            dirs.append(pack((f.a & z).bit_count()&1 for f in w))
    return base,vector_basis(dirs)

def members(chart):
    if chart is None: return
    base,basis = chart
    result=[base]
    for b in basis: result += [x^b for x in result]
    yield from result

def check_random():
    import random
    rng=random.Random(1220)
    for trial in range(100):
        c=Circuit(5)
        for j in range(12):
            op=rng.choice(['not','xor','and'])
            c.add(op,*[rng.randrange(len(c.gates)) for _ in range(1 if op=='not' else 2)])
        key=rng.sample(range(len(c.gates)),4)
        wit=rng.sample(range(len(c.gates)),5)
        charts=[set(members(conditional_chart(c,key,k,wit))) for k in range(16)]
        for x in range(32):
            out=c.evaluate(x)
            k=sum(out[i]<<j for j,i in enumerate(key))
            a=sum(out[i]<<j for j,i in enumerate(wit))
            assert a in charts[k],(trial,x,k,a)
    print('100 fixed-size random DAGs: every concrete key/witness pair lies in its abstract fiber (3200 assignments).')

def check_high_global_rank():
    # 64 key coordinates, 64 correlated witness coordinates, just three
    # residual witness directions once the input formula key is fixed.
    c=Circuit(67)
    key=list(range(64)); w=[]
    for i in range(64): w.append(c.add('xor',key[i],64+i%3))
    chart=conditional_chart(c,key,0x7a61b32ff11cdf09,w)
    assert chart is not None and len(chart[1])==3
    concrete=set()
    for z in range(8):
        out=c.evaluate(0x7a61b32ff11cdf09 | z<<64)
        concrete.add(sum(out[i]<<j for j,i in enumerate(w)))
    assert concrete==set(members(chart))
    print('Global output affine rank 67; key-conditioned witness rank 3, eight exact candidates.')

if __name__=='__main__':
    check_random(); check_high_global_rank()
