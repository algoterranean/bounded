from itertools import product
from pathlib import Path
import importlib.util,sys
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)
def width(f):return 1+max((i for cl in f for i,p in cl),default=-1)
def val(f,w):return all(any(w[i]==p for i,p in cl) for cl in f)
def bits(z,h):return tuple((z>>i)&1 for i in range(h))
def tag(b):return ((0,0),(0,1)) if b else ((0,1),(0,0))
def pad(G,M,s):
    n=width(G);h=(M-1).bit_length();f=list(G)
    for j in range(s):
        for bad in range(M,2**h):
            f.append(tuple((n+j*h+i,1-b) for i,b in enumerate(bits(bad,h))))
    f.append(((n+s*h-1,1),(n+s*h-1,0)))
    return f,n,h
def obs(a,z,A,B,M):
    return tuple((sum(x*y for x,y in zip(row,a))+sum(x*y for x,y in zip(br,z)))%M for row,br in zip(A,B))
# Actual raw formulas arbitrary, hidden witness required only externally.
Gs=[(),((),),(((0,1),),),(((0,0),),),(((0,1),),((0,0),)),(((0,1),(1,0)),)]
liftcount=quotientcount=surjcount=0
for G in Gs:
    aws=[a for a in product(range(2),repeat=width(G)) if val(G,a)]
    for M in (2,4,3,9):
        for s in (1,2):
            f,n,h=pad(G,M,s);raw=N.encode_formula(f)
            for A0 in (tuple([1]*n),tuple([2]*n)):
                A=[A0]
                for B0 in (tuple([1]+[0]*(s-1)),tuple([2]+[0]*(s-1)),tuple([3]+[0]*(s-1))):
                    B=[B0];im={obs((0,)*n,z,A,B,M)[0] for z in product(range(M),repeat=s)}
                    for a in aws:
                        ax=obs(a,(0,)*s,A,B,M)[0]
                        for target in range(M):
                            feasible=[z for z in product(range(M),repeat=s) if obs(a,z,A,B,M)==(target,)]
                            assert bool(feasible)==((target-ax)%M in im)
                            quotientcount+=1
                            if len(im)==M:
                                assert feasible;surjcount+=1
                            if feasible:
                                z=feasible[0];w=a+tuple(b for zz in z for b in bits(zz,h))
                                assert N.raw_verify(raw,w) and val(f,w)
                                liftcount+=1

# Actual fixed prefix classifier. Symbolic source reads only masked summary
# and actual code/earlier elapsed, not hidden witness values.
prefix=[N.encode_formula([tag(b) for b in (1,0,0,1,i)]) for i in (0,1)]
trie=[{}];end={}
for i,p in enumerate(prefix):
    s=0
    for b in p:
        if b not in trie[s]:trie[s][b]=len(trie);trie.append({})
        s=trie[s][b]
    end[s]=(i==0)
q=len(trie)
def row(s,a,w):
    if s in end:return N.Row(q if end[s] else q+1,(0,)*5+(1,)+(1,)*5)
    if a==0:return N.Row(0,(0,)*5+(2,)+(1,)*5)
    if a==3 or a-1 not in trie[s]:return N.Row(q+1,(0,)*5+(1,)+(1,)*5)
    return N.Row(trie[s][a-1],(0,)*5+(2,)+(1,)*5)
rows=tuple(row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
assert all(len(t.actions)==11 and max(t.actions)<3 and t.dest<=q+1 for t in rows)
# Serialize and parse unchanged native rows for one literal code; no
# hidden witness or target assignment is embedded.
E=N.serialize(rows,q,5);de=N.parse(E,5)
assert de==(q,rows)
def actual(s,a,w):return rows[N.scan_index(s,a,w)]
def headed(G,i):
    # All base variables shifted one, dummy tag variable 0.
    return [tag(b) for b in (1,0,0,1,i)]+[tuple((j+1,p) for j,p in c) for c in G]
replays=summarymatches=nonSafe=0
for G in Gs:
    f,n,h=pad(G,4,1)
    G1=headed(f,0);F1=N.encode_formula(G1)
    M1=N.Machine(F1,5,q,actual);M1.run(len(F1)+2)
    assert M1.s==q and 0<M1.t<=len(F1)+2
    for target in range(4):
      # V2: summary and factual earlier record elapsed/code bit; does not
      # read separate witness. Actual terminal raw key tautological/SAT.
      def V2(s):
        return N.encode_formula(headed([tag(b) for b in (*bits(s,2),E[-1],M1.t%2)],1))
      F2=V2(target)
      for a in product(range(2),repeat=n):
        if not val(G,a):continue
        z=(target-sum(a))%4
        w=(0,)+a+bits(z,2);assert N.raw_verify(F1,w)
        actual_summary=(sum(a)+sum(w[1+n+i]*(2**i) for i in range(2)))%4
        assert actual_summary==target and V2(actual_summary)==F2
        summarymatches+=1
        M2=N.Machine(F2,5,q,actual);M2.run(len(F2)+2)
        assert M2.s==q+1
        # invalid submitted witness: header demands a marked width-one
        # assignment, so empty raw witness invalid. YES existence shown
        # independently: original NO on SAT key can still pass this pair.
        assert not N.raw_verify(F2,()) and N.raw_verify(F2,(0,0)) # tautological header
        nonSafe+=1;replays+=1

inject=0
for n in range(1,9):
    outputs={N.encode_formula([tag(b) for b in a]) for a in product(range(2),repeat=n)}
    assert len(outputs)==2**n
    inject+=1
print(f"PASS {quotientcount} exact residue coset tests, {surjcount} surjective summaries, {liftcount} actual raw lifts; {len(rows)} serialized parsed native rows, {summarymatches} real-vs-projected source matches, {replays} actual two-query replays ({nonSafe} SAT-terminal invalid challenge NO), {inject} injective headers")
