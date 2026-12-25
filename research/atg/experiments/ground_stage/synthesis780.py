#!/usr/bin/env python3
"""E780 finite controls: circuit-specialized speculative evaluator CNF,
actual native parse/V and incidence solver. Not a serialized TM Cook-Levin proof."""
from pathlib import Path
import sys,random
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'baseline'/'Track_A'))
from checks import cnf,parse,V
from incidence766 import solve
OPS=('and','or','xor','not')
def gate(op,a,b=0):
    if op=='and':return a&b
    if op=='or':return a|b
    if op=='xor':return a^b
    if op=='not':return 1-a
    raise ValueError(op)
def compile_eval(m,gates,outs,F,known={}):
    """Wire indices start at1; all guesses are free except genuine known bits."""
    try:cs,mx=parse(F)
    except ValueError:return cnf([[]])
    assert len(outs)==mx
    rows=[]
    for a,v in known.items():rows.append([a if v else -a])
    for z,(op,a,b) in enumerate(gates,m+1):
        inputs=[a] if op=='not' else [a,b]
        # one forbidden-clause per bad truth-table row; duplicate inputs harmless
        for bits in product((0,1),repeat=len(inputs)):
            want=gate(op,*bits)
            bad=1-want
            rows.append([(-x if v else x) for x,v in zip(inputs,bits)]+[-z if bad else z])
    rows.extend([[outs[abs(l)-1] if l>0 else -outs[abs(l)-1] for l in C] for C in cs])
    return cnf(rows)
def eval_circuit(x,gates,outs):
    w=[0]+list(x)
    for op,a,b in gates:w.append(gate(op,w[a],w[b] if b else 0))
    return ''.join(str(w[z]) for z in outs)
def check(m,gates,outs,F,known={}):
    G=compile_eval(m,gates,outs,F,known);a,b,t=solve(G)
    ex=any(V(F,eval_circuit(x,gates,outs)) for x in product((0,1),repeat=m) if all(x[j-1]==v for j,v in known.items()))
    assert (a is not None)==ex
    if a is not None:
        # Preserve all unknown input choices represented by the decoded circuit witness,
        # defaulting unmentioned wires to zero.
        bits=tuple(int(a[j-1]) if j<=len(a) else 0 for j in range(1,m+1))
        assert all(bits[j-1]==v for j,v in known.items())
        w=eval_circuit(bits,gates,outs);assert V(F,w)
    return a is not None,b,t,len(G)
def main():
    rng=random.Random(780);yes=0;total=0
    for _ in range(280):
        m=rng.randint(1,5);g=[]
        for j in range(rng.randrange(0,5)):
            i=m+j;op=rng.choice(OPS);a=rng.randint(1,i);b=0 if op=='not' else rng.randint(1,i)
            g.append((op,a,b))
        n=rng.randint(1,5);outs=[rng.randint(1,m+len(g)) for _ in range(n)]
        cs=[[rng.choice((-1,1))*rng.randint(1,n) for _ in range(rng.randrange(0,4))] for _ in range(rng.randrange(0,7))]
        F=cnf(cs);_,mx=parse(F);outs=outs[:mx]
        known={j:rng.randrange(2) for j in range(1,m+1) if rng.randrange(4)==0}
        an,b,t,_=check(m,g,outs,F,known);yes+=an;total+=t
    special=[]
    # Complete raw pair-clause graph; all candidate output wires are the same unknown symbol.
    # The composed instance has repeated unit constraints rather than the raw graph.
    for n in (10,24,48):
        F=cnf([[i,j] for i in range(1,n+1) for j in range(i+1,n+1)])
        an,b,t,s=check(1,[],[1]*n,F);assert an and b==0
        inc=F+cnf([[-1]])
        an,b,t,s2=check(1,[],[1]*n,inc);assert not an and b==0
        special.append((n,len(F),s,s2))
    print(f'E780 circuit synthesis: 280 finite controls, {yes} YES, {total} table transitions; shared-wire composed controls {special}; genuine output V PASS')
if __name__=='__main__':main()
