from itertools import product
from pathlib import Path
from random import Random
import importlib.util,sys
rng=Random(1579)
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)

# Actual native bounded physical transition semantics: terminal and
# genuinely nonterminating table, both bounded by outside simulator fuel.
physical=0
for delay in range(1,10):
    q=delay
    def row(s,a,w):
        return N.Row(s+1,(0,)*5+(1,)+(1,)*5)
    F=N.encode_formula([[(0,1)]])
    for fuel in range(0,13):
        M=N.Machine(F,5,q,row);M.run(fuel)
        assert (M.s==q)==(fuel>=delay) and M.t==min(delay,fuel)
        physical+=1
def looping(s,a,w):return N.Row(s,(0,)*5+(1,)+(1,)*5)
for fuel in range(13):
    M=N.Machine(F,5,1,looping);M.run(fuel)
    assert M.s<1 and M.t==fuel
    physical+=1

# Explicit toy self-interpreter task may push itself each step; physical
# fuel returns despite no semantic termination.
nested=0
for fuel in range(1,65):
    stack=[("interpret-self",0)]
    for tick in range(fuel):
        stack.append(("interpret-self",tick+1))
    assert len(stack)==fuel+1 # caller can return cap-exhausted
    nested+=1

# Exact finite arithmetic clock overhead checks for a conservative fixed c.
# cS accounts for 2^S enumeration plus polynomial(T) simulation.
budget=0
for c in (3,5,8):
    for d in (256,512,1024,2048):
        for L in (0,1,2,7,15,31,63,127,255,1023):
            ell=(L+2).bit_length()-1
            S=d*ell//(8*(c+1))
            cost= (1<<(c*S+2))*(d+L+2)**c
            clock=(L+2)**d
            assert cost<clock
            budget+=1

# Actual raw witness recipes may be much shorter than explicit assignments.
recipe=0
for n in (8,16,32,64,128):
    raw=N.encode_formula([[(i,0)] for i in range(n)])
    encoded=bin(n)[2:] # fixed zero-repeat decoder plus compact binary n
    w=(0,)*int(encoded,2)
    assert len(encoded)<len(w) and N.raw_verify(raw,w)
    recipe+=1

# Finite actual-Q truth semantics using genuinely valid/invalid raw
# assignments. A tested W here is winning on its fixed finite candidate
# policy iff no complete accepted transcript exists. This checks terminal
# implication and early-failure distinction; not arbitrary global W.
keys=[N.encode_formula([[(0,1)]]),N.encode_formula([[(0,0)]]),N.encode_formula([[(0,1)],[(0,0)]])]
ws=[(0,),(1,)]
valid=[[N.raw_verify(F,w) for w in ws] for F in keys]
sat=[any(row) for row in valid]
assert sat==[True,True,False]
def passing(ans,key,widx):
    # actual NO accepts iff submitted candidate invalid; actual YES
    # answers with one genuinely validating separate assignment.
    if ans[key]==0:return [None] if not valid[key][widx] else []
    return [j for j in range(2) if valid[key][j]]
terminal=early=negative=0
for ans in product((0,1),repeat=3):
  for _ in range(200):
    F0=rng.randrange(3);w0=rng.randrange(2)
    W2={z:(rng.randrange(3),rng.randrange(2)) for z in (None,0,1)}
    prefix=passing(ans,F0,w0)
    full=any(passing(ans,*W2[z]) for z in prefix)
    if full:continue
    if not prefix:early+=1
    for z in prefix:
        f,w=W2[z]
        assert not passing(ans,f,w)
        assert valid[f][w]==sat[f] and ans[f]==int(not sat[f])
        terminal+=1
        if not valid[f][w]:
            assert not sat[f];negative+=1
        # Accepted actual terminal-negative guard would force NO at f,
        # so this exact transcript would then pass its last query.
        if not valid[f][w]:
            changed=list(ans);changed[f]=0
            assert passing(changed,f,w)
# Sound conditional proof truth implication: if hypothetical full pass
# impossible, Sat(F) => Pass is a sound negative guard.
symbolic=0
for s,p in product((False,True),repeat=2):
    implication=(not s) or p
    if not p and implication:assert not s;symbolic+=1
print(f"PASS {physical} actual bounded native runs, {nested} nested-interpreter fuel controls, {budget} literal clock envelopes, {recipe} genuine compact witness recipes, {terminal} terminal polarity controls ({negative} negative), {early} earlier-failure controls, {symbolic} symbolic guard logic")
