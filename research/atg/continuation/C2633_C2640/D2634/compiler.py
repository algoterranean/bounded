"""Actual additive shared-decoder NAND compiler, compatible with D2626 packed source."""
class DAG:
    def __init__(self,n):
        self.n=n
        self.rows=[]
    def nand(self,a,b):
        assert 0<=a<self.n+len(self.rows) and 0<=b<self.n+len(self.rows)
        j=self.n+len(self.rows);self.rows.append((a,b));return j
    def neg(self,a):return self.nand(a,a)
    def band(self,a,b):return self.neg(self.nand(a,b))
    def bor(self,a,b):return self.nand(self.neg(a),self.neg(b))
    def xor(self,a,b):
        x=self.nand(a,b);return self.nand(self.nand(a,x),self.nand(b,x))
    def consts(self):
        n0=self.neg(0);one=self.nand(0,n0);zero=self.neg(one)
        return zero,one
    def clone(self):
        d=DAG(self.n);d.rows=self.rows.copy();return d
    def pack(self,G):
        assert len(self.rows)==G
        w=(self.n+G).bit_length()
        return sum(a<<(w*(2*j+i)) for j,row in enumerate(self.rows) for i,a in enumerate(row))
def minterms(d,indices,neg,one):
    rows=[one]
    for i in indices:
        rows=[d.band(a,neg[i]) for a in rows]+[d.band(a,i) for a in rows]
    return rows
def correction_bound(ell,q,b):
    return ell+2+4*((1<<b)-1)+4*((1<<(q-b))-1)+3*((1<<(1<<b))-1)+5*(1<<(q-b))+2*(ell-q)
def correction(d,ell,q,b,block,pattern):
    """Arbitrary 2^q-bit table on aligned block 'block', zero elsewhere."""
    assert 1<=ell<=d.n and 0<=b<=q<=ell
    assert 0<=block<1<<(ell-q) and 0<=pattern<1<<(1<<q)
    begin=len(d.rows)
    neg=[d.neg(i) for i in range(ell)]
    one=d.nand(0,neg[0]);zero=d.neg(one)
    low=minterms(d,range(b),neg,one)
    high=minterms(d,range(b,q),neg,one)
    dictionary=[zero]
    for m in range(1,1<<len(low)):
        lowbit=m&-m
        dictionary.append(d.bor(dictionary[m^lowbit],low[lowbit.bit_length()-1]))
    out=zero;mask=(1<<len(low))-1
    for i,s in enumerate(high):
        identity=(pattern>>(len(low)*i))&mask
        out=d.bor(out,d.band(s,dictionary[identity]))
    # Guard exactly the high address block within first 2^ell rows.
    for j in range(q,ell):
        literal=j if (block>>(j-q))&1 else neg[j]
        out=d.band(out,literal)
    assert len(d.rows)-begin==correction_bound(ell,q,b)
    assert out==d.n+len(d.rows)-1
    return out
def pad(d,out,G):
    missing=G-len(d.rows); assert missing>=2 and out==d.n+len(d.rows)-1
    if missing%2:
        na=d.neg(out);one=d.nand(out,na);out=d.nand(na,one);missing-=3
    for _ in range(missing//2):out=d.neg(d.neg(out))
    assert len(d.rows)==G and out==d.n+G-1
    return d.pack(G)
def physical(N,G,c,x):
    w=(N+G).bit_length();mask=(1<<w)-1;q=x%(1<<N)
    for j in range(G):
        a=(c>>(w*2*j))&mask;b=(c>>(w*(2*j+1)))&mask
        v=1-(((q>>a)&1)*((q>>b)&1))
        q=(q+(v<<(N+j)))%(1<<(N+G))
    return (q>>(N+G-1))&1
def reference_table(d,ell):
    count=1<<ell;mask=(1<<count)-1
    wires=[sum(1<<j for j in range(count) if (j>>i)&1) if i<ell else 0 for i in range(d.n)]
    for a,b in d.rows:wires.append(mask^(wires[a]&wires[b]))
    return wires[-1]
def adaptive_inverse(d,baseline_wire,ell,q,b,block,pattern,G):
    """Append correction to prior compact DAG, output compact and padded reply."""
    d=d.clone();corr=correction(d,ell,q,b,block,pattern)
    out=d.xor(baseline_wire,corr)
    assert len(d.rows)+2<=G
    p=d.clone();code=pad(p,out,G)
    return d,out,code
