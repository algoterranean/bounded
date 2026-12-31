from guarded import *
for K in [Field(2,(0,1)),Field(3,(0,1)),Field(3,(1,0,1))]:
    E=Extension(K)
    assert E.add(E.mul(K.q,K.q),E.add(E.mul(E.b,K.q),E.c))==0
    print('field',K.q,'extension',E.q,'quadratic',E.b,E.c,flush=True)
    # Empty and empty clause are actual SAT/nonSAT, nonempty unit in F3.
    fixtures=[[],[[]]]
    if K.q==3:fixtures.append([[(0,True)]])
    for cls in fixtures:
        raw=tuple(R.N.encode_formula(cls));D=build(raw,K);z=metadata(D);n,k,m,s0,T,mask,w=z
        assert guard(z,K,D.E,1)
        # actual selected A and two arbitrary field masks, full padded H^q-H.
        A=contraction(T,(n,n,n),mask,K)
        bs=[tuple(1 if i%3==0 else 0 for i in range(n)),tuple(i%K.q for i in range(n))]
        ds=[detector(A,contraction(T,(n,n,n),b,K),K)for b in bs]
        assert all(v<=2*m<=k-n for v in ds)
        ok=0
        for bits in product([0,1],repeat=D.D.n):
            s=D.D.eval(bits,0,K)
            good=all(S.eval_eq(eq,s,K)for eq in D.D.eqs)
            assert good==R.N.raw_verify(raw,bits)
            if good:
                ww=lift(raw,bits,D);assert project(raw,ww,D)==W.mark(bits);ok+=1
        print('raw',len(raw),'shape',n,'threshold',k,'core',3*m,s0,'delta',k-n,'detector',ds,'lift/project',ok,flush=True)
        # Mutate explicit mask to zero, guard rejects.
        assert not guard((n,k,m,s0,T,(0,)*n,w),K,E,1)
K=Field(3,(0,1));E=Extension(K);raw=();data=build(raw,K);z=metadata(data);n,k,m,s0,T,mask,w=z
F=packet(z,K,E);decoded=decode(F,K,E,1)
assert decoded is not None and tuple(decoded[4])==tuple(T) and decoded[5]==mask and decoded[6]==w
assert guard(decoded,K,E,1)
ww=lift(raw,(),data);assert verify(F,ww,K,1) and project(raw,ww,data)==W.mark(())
# Nontrivial non-unit scalar coefficient of constant slice (second A).
A=contraction(T,(n,n,n),tuple(K.mul(2,x)for x in mask),K)
B=contraction(T,(n,n,n),tuple(i%3 for i in range(n)),K)
r=detector(A,B,K);assert r<=2*m
bad=(n,k,m,s0,T,(3,)+mask[1:],w)
assert not guard(bad,K,E,1)
assert decode(W.mark((1,0)),K,E,1)is None
assert R.N.raw_verify(W.unmark(rank_map(W.mark((1,0)),K,1)),())==False
print('marked actual guard',len(F),'bits, ground CP',len(ww),'bits, scaled invertible mask detector',r,'malformed 3 rejects',flush=True)
