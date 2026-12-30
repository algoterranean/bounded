# Concrete rectangular bounded-width CNF (one-hot var selector, sign).
# Toy fixed three-neighbor cellular transition; not a compiler for arbitrary TM.
from itertools import product
from random import Random

def rule(a,b,c):
    return (a and not b) ^ c

def direct(m,T,cells):
    all_rows = []
    for x in range(1<<m):
        prev=[bool((x>>j)&1) if j<m else False for j in range(cells)]
        all_rows.extend(prev)
        for t in range(T):
            prev=[rule(prev[(j-1)%cells],prev[j],prev[(j+1)%cells])
                  for j in range(cells)]
            all_rows.extend(prev)
    return all_rows

def build_explicit(m,T,cells):
    # Independent explicit nested enumeration of actual constraints.
    ix=lambda x,t,j: ((x*(T+1)+t)*cells+j)
    F=[]
    for x in range(1<<m):
        for j in range(cells):
            lit=(ix(x,0,j), bool((x>>j)&1) if j<m else False)
            F.append([lit]*4)
        for t in range(T):
            for j in range(cells):
                for a,b,c in product((False,True),repeat=3):
                    F.append([(ix(x,t,(j-1)%cells),not a),
                              (ix(x,t,j),not b),
                              (ix(x,t,(j+1)%cells),not c),
                              (ix(x,t+1,j),rule(a,b,c))])
    return F

def read_literal(m,T,cells,cl,slot):
    # Compact-index decoder: arithmetic on binary address, no run or witness.
    per=cells*(1+8*T)
    x,r=divmod(cl,per)
    if r<cells:
        return (x*(T+1)*cells+r, bool((x>>r)&1) if r<m else False)
    t,r=divmod(r-cells,8*cells)
    j,p=divmod(r,8)
    if slot==3:
        return (((x*(T+1)+t+1)*cells+j),
                rule(bool(p&4),bool(p&2),bool(p&1)))
    j2=(j+slot-1)%cells
    return (((x*(T+1)+t)*cells+j2), not bool(p&(4>>slot)))

def read_bit(m,T,cells,pos):
    V=(1<<m)*(T+1)*cells
    cl,r=divmod(pos,4*(V+1))
    slot,addr=divmod(r,V+1)
    var,sign=read_literal(m,T,cells,cl,slot)
    return sign if addr==V else addr==var

def encode(F,V):
    s=bytearray(len(F)*4*(V+1))
    for j,cl in enumerate(F):
        for k,(v,b) in enumerate(cl):
            pos=(j*4+k)*(V+1)
            s[pos+v]=1
            s[pos+V]=int(b)
    return s

def decode(Fbits,V):
    F=[]
    width=V+1
    for i in range(0,len(Fbits),4*width):
        cl=[]
        for j in range(4):
            r=i+j*width
            sel=Fbits[r:r+V]
            assert sum(sel)==1
            cl.append((sel.index(1),bool(Fbits[r+V])))
        F.append(cl)
    return F

def sat(F,w):
    return all(any(w[v]==b for v,b in cl) for cl in F)

bits=clauses=terminal=tamper=0
for m in range(1,4):
    T=m+2
    cells=m+2
    V=(1<<m)*(T+1)*cells
    F=build_explicit(m,T,cells)
    encoded=encode(F,V)
    assert decode(encoded,V)==F
    for j,cl in enumerate(F):
        assert all(read_literal(m,T,cells,j,s)==literal for s,literal in enumerate(cl))
    clauses+=len(F)
    for pos,b in enumerate(encoded):
        assert int(read_bit(m,T,cells,pos))==b
    bits+=len(encoded)
    w=direct(m,T,cells)
    assert sat(F,w)
    for x in range(1<<m):
        for j in range(cells):
            addr=(x*(T+1)+T)*cells+j
            assert w[addr] is not None
            bad=w.copy();bad[addr]=not bad[addr]
            assert not sat(F,bad)
            terminal+=1
            tamper+=1
    # All patterns in truth-table local clauses equivalent to rule.
    for a,b,c,y in product((False,True),repeat=4):
        local=all((a,b,c)!=(i,j,k) or y==rule(i,j,k)
                  for i,j,k in product((False,True),repeat=3))
        assert local==(y==rule(a,b,c))
print(f"Actual rectangular CNF clauses: {clauses}")
print(f"Exact indexed encoding bit comparisons: {bits}")
print(f"Terminal projection positions: {terminal}")
print(f"Single-bit wrong-output witness rejections: {tamper}")
