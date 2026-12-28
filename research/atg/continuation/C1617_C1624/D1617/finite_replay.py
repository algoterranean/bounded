"""Literal exact-lookup native trie and protected table counterexample.
Small proof branch is toy sound grammar; ordinary model theorem is external."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1609_C1616"/"D1609"/"relative.py"
sp=importlib.util.spec_from_file_location("relative1617",P)
R=importlib.util.module_from_spec(sp);sys.modules[sp.name]=R;sp.loader.exec_module(R)
# relative.py carries fixture checks by design; exclude inherited output.
A=R.A;N=A.N;enc=R.enc;parse=R.parse;width=R.width;mark=R.mark;verify=R.verify
def OR(keys):
    # exactly one chosen branch suffices; at least one selector asserted
    cs=[tuple((i,1) for i in range(len(keys)))];offset=len(keys)
    for i,K in enumerate(keys):
        q=parse(K)
        cs.extend(((i,0),)+tuple((offset+j,b) for j,b in c) for c in q)
        offset+=width(q)
    if offset:cs.append(((offset-1,0),(offset-1,1)))
    return enc(tuple(cs))
def allw(F):
    return [mark(w) for w in product((0,1),repeat=width(parse(F))) if verify(F,mark(w))]
def bad(p):return OR(tuple(F for F,b in p if not b))
def target(anchor,L,p):return OR((anchor,R.proof_branch(anchor,L),bad(p)))
def literal_lookup(p):
    # genuine actual finite-state exact raw equality, EOF checked so prefix
    # collisions with longer words are not mistaken for matches.
    trie=[{}];sign={}
    for F,b in p:
        s=0
        for bit in F[:-1]:
            if bit not in trie[s]:trie[s][bit]=len(trie);trie.append({})
            s=trie[s][bit]
        if s not in sign:sign[s]=b # first exact table match
    q=len(trie)
    stay=(0,)*5+(1,)+(1,)*5;advance=(0,)*5+(2,)+(1,)*5
    def row(s,a,w):
        if a==0:return N.Row(0,advance)
        if a==3:return N.Row(q if sign.get(s,1) else q+1,stay)
        if a-1 not in trie[s]:return N.Row(q,stay)
        return N.Row(trie[s][a-1],advance)
    rows=tuple(row(s,a,(0,)*5) for s in range(q) for a in range(4) for _ in range(243))
    E=N.serialize(rows,q,5);assert N.parse(E,5)==(q,rows)
    def run(F):
        M=N.Machine(F[:-1],5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
        d=M.run(len(F)+1);assert d>=q and M.t<=len(F)+1
        return d==q,M.t
    return E,run,q
pos=enc((((0,1),),));neg=enc(((),));p=((pos,1),(neg,0))
E,run,q=literal_lookup(p);B=bad(p);assert not allw(B)
# Actual true and counterfactual false table entries demonstrate Bad semantics.
wrong=((pos,0),(neg,1));assert allw(bad(wrong))
# New queries are not raw literal table entries; actual default sign YES.
newpos=enc((((0,1),),((0,0),(0,1))))
newneg=enc((((0,1),),((0,0),),((0,0),(0,1))))
runs=0
for F,expected in ((pos,1),(neg,0),(newpos,1),(newneg,1)):
    v,t=run(F);assert v==bool(expected);runs+=1
assert allw(pos) and not allw(neg) and allw(newpos) and not allw(newneg)
# Actual ordinary relative transport fixture for newneg -> protected disjunction.
# F is inconsistent, hence any output circuit suffices; ER proof checks
# exact reconstructed counterexample rather than accepting arbitrary output.
B=target(neg,0,p);assert not allw(B)
nf=width(parse(newneg));nb=width(parse(B))
T={"g":[["1"],["0"]],"o":[nf+1]+[nf+2]*nb}
n,C=A.counterexample(newneg,(B,),(False,),T);pi=A.resprove(n,C)
assert pi is not None and A.check_er(n,C,pi)
# Exhaustive actual proof-target verifier rejects same transport on positive source.
Tpos={"g":[["1"],["0"]],"o":[width(parse(newpos))+1]+[width(parse(newpos))+2]*nb}
nn,CC=A.counterexample(newpos,(B,),(False,),Tpos)
assert A.resprove(nn,CC) is None
print(dict(literal_trie_states=q,code_bits=len(E),actual_native_runs=runs,old_truthful_bad_omitted=True,
           wrong_table_bad_witnessed=True,new_default_yes_positive=True,new_default_yes_negative=True,
           exact_relative_ER_steps=len(pi),positive_false_certificate_rejected=True))
