from succinct import *
p,T=dense_reference()
def from_table(m,mask):
    # Include tautological occurrences to retain exact width for no-clause case.
    C=[[(i,True),(i,False)]for i in range(m)]
    for a in range(1<<m):
        if not mask>>a&1:
            C.append([(i,not bool(a>>i&1))for i in range(m)])
    return tuple(N.encode_formula(C))
total=sat=bad=0
for mask in range(16):
    raw=from_table(2,mask);M=Mutated(raw,1)
    ts=actual_dense_mutation(M,p,T)
    ok=P.check(T.T,T.d,ts,U.mul2)
    assert ok==(mask==0)
    for v in product((0,1),repeat=2):
        i=sum(b<<j for j,b in enumerate(v));assert M.changed(i)==int(N.raw_verify(raw,v))
        if N.raw_verify(raw,v):
            x,y,z=M.witness_difference(v)
            # Independently compare actual dense binary tensor coordinate.
            cp=sum(a[x]&b[y]&c[z]for a,b,c in ts)%2
            assert cp^T.T[(x*T.d[1]+y)*T.d[2]+z]==1
            bad+=1
    total+=1;sat+=mask!=0
print('actual dense known-SAT base',p.n,p.k,'all modified CP masks',total,'invalid',sat,'explicit mismatch coords',bad,flush=True)
# Variable unary j, lengths physically too huge; exact address/coordinate
# witness difference using symbolic canonical factors.
for m in (4,12,25):
    raw=tuple(N.encode_formula([[(i,True)]for i in range(m)]));M=Mutated(raw)
    assert M.m==m
    v=(1,)*m;i,y,z=M.witness_difference(v)
    assert M.changed(0)==0
    assert M.bit(M.p.length-1)==1
    print('succinct variable j',M.p.j,'side bits',M.p.N.bit_length(),'CP length bits',M.p.length.bit_length(),'mismatch coords bits',i.bit_length(),y.bit_length(),z.bit_length(),flush=True)
