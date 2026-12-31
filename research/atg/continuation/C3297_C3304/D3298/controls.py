from projectseq import *
from canon import Plan,reference_base
def live_control(terms,d,k,j):
    assert j>=2
    out=[]
    for h,n in enumerate(d):
        layers=[]
        for r in range(j):
            w0=1 if r==0 else 2
            w1=1 if r==j-1 else 2
            layers.append({(t,x):tuple(terms[(t+i)%k][h][x] << (0 if w1==1 else t%2) for i in range(w0))
                           for t in range(k)for x in range(n)})
        out.append(Train((1,)+(2,)*(j-1)+(1,),1,1,layers))
    return out
def reverse(z):
    ls=[]
    for r in reversed(range(len(z.layers))):
        ls.append({key:tuple(sum(((row>>i)&1)<<h for h,row in enumerate(mat))for i in range(z.widths[r+1]))for key,mat in z.layers[r].items()})
    return Train(z.widths[::-1],z.final,z.initial,ls)
R0=A.ST.compile_system([('const',0,0,None)]);d=R0.dim;terms=P.unpack(R0.witness({0:0},A.mul2),d);k=len(terms);j=5
tr=live_control(terms,d,k,j)
assert full_mismatch(bytes(R0.T),d,k,j,tr) is None
fs,path=project_sequence(R0.T,d,k,j,tr,[True]*(j-1))
assert len(path)==j-1 and P.check(R0.T,d,fs,A.mul2)
bad=[]
for h in range(j):
    try:project_terms(R0.T,d,k,j,tr,h)
    except ValueError:bad.append(h)
assert bad==list(range(j))
rev=[reverse(z)for z in tr]
assert full_mismatch(bytes(R0.T),d,k,j,rev) is None
assert P.check(R0.T,d,project_sequence(R0.T,d,k,j,rev,[False]*(j-1))[0],A.mul2)
print('actual ST j5 cross-state permutation at every digit; exact full equality, left/right projections; all D3290 active digits fail',len(bad))
# Distinct dynamic matrices survive in original source, but live state makes singleton factorization exact.
bad0=tr[0].layers[-1].copy()
tr[0].layers[-1]=bad0.copy()
r=next((key,i)for key,m in bad0.items()for i,v in enumerate(m)if v)
key,i=r;tmp=list(bad0[key]);tmp[i]^=1;tr[0].layers[-1][key]=tuple(tmp)
assert full_mismatch(bytes(R0.T),d,k,j,tr) is not None
tr[0].layers[-1]=bad0
print('actual corrupted last active row detected',1)
# Native literal wire j=1 plus malformed schedule.
raw=A.N.encode_formula([]);F=W.mark(raw)
inp=compact_sat_map(F,False);w=compact_seq_up(F,W.mark(()),False)
assert compact_verify_seq(inp,w,False) and compact_seq_down(F,w,False)==W.mark(())
a=W.parseframes(W.unmark(w),2);bad=W.mark(W.frame([a[0],(1,)]))
assert parse_seq(bad,1) is None and not compact_verify_seq(inp,bad,False)
print('literal sequential wrapper genuine j1 positive, Val projection and wrong schedule reject',1,1,1)
# No huge growing base. Actual j1 padded base, formal j4 product only.
p=Plan(raw,1,1);terms=reference_base(p,p.eval(()));d=(p.n,)*3;k=p.k
dat=A.base(raw,1,1);T=dat[4].T
fs,path=project_sequence(T,d,k,4,live_control(terms,d,k,4),[True]*3)
assert A.U.project(raw,W.mark(P.pack(fs)),dat[:6],1)==W.mark(())
print('actual padded SAT base (j1 guard only), formal j4 sequential projection Val',p.n,k,len(path))
