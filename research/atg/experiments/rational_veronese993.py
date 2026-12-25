"""Finite actual controls for G993 parity-normalized rational Veronese sections."""
from random import Random
from itertools import product
rng=Random(993)
counts={"maps":0,"assignments":0,"actual_fixed_points":0,"rank_one_coordinates":0,"prime_period":0}
def evaluate(gates,outputs,x):
    v=list(x)
    for op,a,b in gates:
        v.append((v[a]^v[b]) if op=="+" else (v[a]&v[b]) if op=="*" else 0)
    return tuple(v[i] for i in outputs)
def make_H(n,G,outs):
    h=[]
    def gate(op,a=0,b=0):
        h.append((op,a,b));return n+len(h)-1
    def apply(ins):
        v=list(ins)
        for op,a,b in G:v.append(gate(op,v[a],v[b]))
        return [v[i] for i in outs]
    x=list(range(n));gx=apply(x);ggx=apply(gx)
    b=x[0]
    for j in x[1:]:b=gate("+",gate("+",b,j),gate("*",b,j))
    terms=[gate("+",b,gate("+",a,c)) for a,c in zip(ggx,x)]
    M=terms[0]
    for a in terms[1:]:M=gate("*",M,a)
    ho=[gate("+",j,gate("*",M,gate("+",gj,j))) for j,gj in zip(x,gx)]
    return h,ho
for n in (1,2,3):
    for _ in range(120):
        G=[]
        for j in range(rng.randrange(1,10)):
            G.append((rng.choice(("+","*","0")),rng.randrange(n+j),rng.randrange(n+j)))
        outs=[rng.randrange(n+len(G)) for _ in range(n)]
        H,ho=make_H(n,G,outs)
        assert len(H)>0
        fixed=[]
        for x in product((0,1),repeat=n):
            gx=evaluate(G,outs,x);ggx=evaluate(G,outs,gx)
            expected=gx if ggx==x else x
            hx=evaluate(H,ho,x)
            assert hx==expected and evaluate(H,ho,hx)==x
            counts["assignments"]+=1
            if hx==x:
                fixed.append(x)
                z=list(x)
                for op,a,b in H:z.append((z[a]^z[b]) if op=="+" else (z[a]&z[b]) if op=="*" else 0)
                for j,(op,a,b) in enumerate(H,n):
                    assert ((z[j]**2+z[a]**2+z[b]**2)%2==0 if op=="+" else (z[j]**2+z[a]*z[b])%2==0 if op=="*" else z[j]==0)
                assert all((z[ho[i]]**2+z[i]**2)%2==0 for i in range(n))
                assert any(x)==any(z)
                if any(z):
                    counts["actual_fixed_points"]+=1
                    W=[[a*b for b in z] for a in z]
                    s=next(i for i in range(len(z)) if W[i][i])
                    assert [row[s] for row in W]==z
                    counts["rank_one_coordinates"]+=1
        assert len(fixed)>=2 and len(fixed)%2==0
        counts["maps"]+=1
for p in (2,3,5,7):
    for n in (1,2):
        vs=list(product(range(p),repeat=n));zero=vs[0]
        for _ in range(50):
            G={v:rng.choice(vs) for v in vs};G[zero]=zero
            def step(x,k):
                for i in range(k):x=G[x]
                return x
            H={x:(G[x] if step(x,p)==x else x) for x in vs}
            for x in vs:
                y=x
                for i in range(p):y=H[y]
                assert y==x
            assert H[zero]==zero
            f=[v for v in vs if H[v]==v]
            assert len(f)>=p and len(f)%p==0
            counts["prime_period"]+=1
print("PASS",counts)
