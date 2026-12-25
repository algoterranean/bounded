"""Finite controls for actual bounded-occurrence p-copy sparse Chevalley reduction."""
from itertools import product
from collections import Counter
from random import Random
rng=Random(1003)
counts={"instances":0,"occurrence_checks":0,"actual_graphs":0,"orbit_rotations":0,"root_witnesses":0}
for p,n in ((2,1),(2,2),(2,3),(3,1),(3,2),(5,1),(5,2)):
    for _ in range(15):
        G=[]
        for j in range(rng.randint(1,5)):
            G.append((rng.choice(("+","*")),rng.randrange(n+j),rng.randrange(n+j)))
        O=[rng.randrange(n+len(G)) for _ in range(n)]
        R=[]
        def gate(op,*xs):
            R.append((op,tuple(xs)));return n+len(R)-1
        def add(a,b):return gate("+",a,b)
        def mul(a,b):return gate("*",a,b)
        def neg(a):
            z=a
            for _ in range(p-2):z=add(z,a)
            return z
        def sub(a,b):return add(a,neg(b))
        def powpm1(a):
            z=a
            for _ in range(p-2):z=mul(z,a)
            return z
        def apply(ins):
            v=list(ins)
            for op,a,b in G:v.append(gate(op,v[a],v[b]))
            return [v[o] for o in O]
        x=list(range(n));gx=apply(x);gp=gx
        for _ in range(p-1):gp=apply(gp)
        inds=[powpm1(a) for a in x]
        b=inds[0]
        for c in inds[1:]:b=sub(add(b,c),mul(b,c))
        terms=[sub(b,powpm1(sub(a,c))) for a,c in zip(gp,x)]
        M=terms[0]
        for z in terms[1:]:M=mul(M,z)
        out=[add(a,mul(M,sub(z,a))) for a,z in zip(x,gx)]
        # Bounded-fanout expansion: every original operand occurrence has distinct copy leaf.
        uses=Counter(v for op,args in R for v in args);uses.update(out)
        S=[];leaves={}
        def sg(op,*args):
            S.append((op,tuple(args)));return n+len(S)-1
        def tree(root,c):
            if c==0:return []
            if c==1:return [sg("c",root)]
            l=sg("c",root);r=sg("c",root)
            return tree(l,c//2)+tree(r,c-c//2)
        def setup(old,new,inp=False):
            if inp and uses[old]:new=sg("c",new)
            leaves[old]=tree(new,uses[old])
        for i in range(n):setup(i,i,True)
        for j,(op,args) in enumerate(R,n):
            newargs=[leaves[v].pop() for v in args];z=sg(op,*newargs)
            setup(j,z)
        # Fresh ports.
        ports=[sg("c",leaves[v].pop()) for v in out]
        assert all(not a for a in leaves.values())
        B=n+len(S)
        eqs=[];h=[]
        for j in range(p):
            off=j*B
            if j:
                eqs.extend(("c",off+i,((j-1)*B+ports[i],)) for i in range(n))
            eqs.extend((op,off+i,tuple(off+a for a in args)) for i,(op,args) in enumerate(S,n))
        h=[(i,ports[i]) for i in range(n)]
        occ=Counter()
        for op,z,args in eqs:
            assert len(set((z,)+args))==1+len(args)<=3
            assert all(a<z for a in args)
            occ.update((z,)+args)
        for a,b0 in h:occ.update((a,b0))
        assert max(occ.values())<=3
        assert len(eqs)==p*B-n
        counts["occurrence_checks"]+=len(occ)
        def valid_g(v):
            for op,z,args in eqs:
                vals=[v[a] for a in args]
                want=vals[0] if op=="c" else (sum(vals) if op=="+" else vals[0]*vals[1])
                if v[z]!=want%p:return False
            return True
        def common(v):return all(v[a]==v[b0] for a,b0 in h)
        root_count=0
        for x0 in product(range(p),repeat=n):
            v=list(x0)
            for op,z,args in eqs:
                vals=[v[a] for a in args]
                want=vals[0] if op=="c" else (sum(vals) if op=="+" else vals[0]*vals[1])
                assert z==len(v);v.append(want%p)
            assert valid_g(v) and any(x0)==any(v)
            counts["actual_graphs"]+=1
            if common(v):
                root_count+=1
                if any(v):counts["root_witnesses"]+=1
            else:
                w=tuple(v[B:]+v[:B]);assert w!=tuple(v)
                for j in range(p):
                    assert valid_g(w) and not common(w)
                    w=w[B:]+w[:B]
                    counts["orbit_rotations"]+=1
                assert w==tuple(v[B:]+v[:B])
        assert root_count>=p and root_count%p==0
        counts["instances"]+=1
print("PASS",counts)
