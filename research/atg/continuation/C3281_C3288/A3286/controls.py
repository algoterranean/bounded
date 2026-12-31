from parity import *
sys.path.insert(0,str(D/'C3241_C3248/ROOT3247'))
import update3247 as U
# Two identical literal product terms cancel over GF2, even under aliases.
for m in [(1,2,3),(1,-2,1),(3,2,-3)]:
    S=raw([[1,-1],[2,-2],[3,-3]])
    def cert(M,i,n,z,b):
        assert not b and not n and z==M.zero
        return M.zz
    seed,T,mp,refs,P,stat=build_seed((0,),(1,1,1),2,S,m*2,cert)
    print('actual two-term cancellation',m,len(seed),len(T),len(refs),stat,len(P.records),flush=True)
# Actual ST normalization of one literal add output over variable x1,x2,x3.
# Use original symbolic ST central / copy / auxiliary placement and exact R.T.
def st_core(eq):
    R=U.ST.compile_system([eq]);a,b,c=R.dim
    xs=sorted(R.central);n=max(xs)+1; assert n<=3
    op,w,u,v=eq; W=w+1
    if op=='add':
        x,y=u+1,v+1; src=[[x,y,-W],[x,-y,W],[-x,y,W],[-x,-y,-W]]
    elif op=='const':src=[[W if u else -W]]
    else:raise ValueError
    S=raw(src+[[i,-i]for i in range(1,n+1)])
    def base(M):
        s={v:i+1 for i,v in R.central.items()};s.update({v:i+1 for v,i in R.copies.items()})
        for i,j in R.auxiliaries:s[i]=s[j]
        terms=[]
        for i,(rs,cs) in enumerate(R.matrices):
            terms.extend([M.one if j in rs else M.zero for j in range(a)])
            terms.extend([M.one if j in cs else M.zero for j in range(b)])
            terms.extend([M.one if j==i else s[i] if j==c-1 else M.zero for j in range(c)])
        for j,M0 in enumerate(R.blocks):
            def bit(x):return s[x[1]] if isinstance(x,tuple) else M.one if x else M.zero
            A=[[bit(x)for x in row]for row in M0]
            for l in range(2):
                x=[M.zero]*a;y=[M.zero]*b;z=[M.zero]*c
                for i in range(3):x[3*j+i]=A[i][l]
                y[3*j+l]=M.one;y[3*j+2]=A[l][2];z[-1]=M.one
                terms.extend(x+y+z)
        assert len(terms)==R.k*(a+b+c)
        return terms
    def cert(M,cell,norm,z,b):
        # Row source is consulted only on the normalized Schur residual;
        # all other entries have constant parity after exact pair cancellation.
        chain=M.chain(norm)
        refs=[M.zz]+[i for w in chain[1:]for i in M.defs[w]]
        if any(q not in (M.zero,M.one)for q in norm):refs+=list(range(len(src)))
        return M.prove({z if b else -z},refs,list(range(1,n+1)))
    # Actual selected coordinates of the ST core: preserve original k slots
    # and literal factors, using the D3218 single-cell verifier as projection.
    cells=[(0,0,0),(1,1,c-1),(2,2,c-1),(0,1,c-1),(a-1,b-1,c-1)]
    for i,j,h in dict.fromkeys(cells):
        def proj(M):
            B=base(M);s=a+b+c
            return [B[l*s+v]for l in range(R.k)for v in (i,a+j,a+b+h)]
        bit=R.T[(i*b+j)*c+h]
        seed,T,mp,refs,P,stat=build_seed((bit,),(1,1,1),R.k,S,proj,cert)
        print('actual ST cell',eq,R.dim,R.k,(i,j,h),'source/target/seed',len(S),len(T),len(seed),'mapped rows',len(refs),'terms/remaining/cells',stat,'records',len(P.records),flush=True)
        from seed import decode
        Q=State(S);rr,end=decode(seed)
        for r in rr:Q.emit(r)
        assert Q.db==P.db and 0<=end<len(Q.db)
for e in [('const',0,0,None),('add',2,0,1)]:st_core(e)
