"""Native positive feature cubes and static forced-suffix comparison."""
from pathlib import Path
from itertools import product,combinations
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V,table,read_table
F=cnf([[-1],[2]]);A=cnf([[-1]]);B=cnf([[2]])
m=2;h=3;subs=[(0,1),(0,2),(1,2),(0,1,2)];J=len(subs);v=h+J
a=[m+i+1 for i in range(h)];z=[m+h+j+1 for j in range(J)]
def gate(j,shared):
    S=subs[j];t=len(S);zz=z[j]
    if shared:
        p=a[S[0]] if t==2 else z[subs.index(S[:-1])]
        w=a[S[-1]]
        clauses=[[-zz,p],[-zz,w],[zz,-p,-w]]
        assert len(cnf(clauses))==60+9*zz+6*p+6*w
    else:
        clauses=[[-zz,a[i]] for i in S]+[[zz]+[-a[i] for i in S]]
        assert len(cnf(clauses))==24*t+12+3*(t+1)*zz+6*sum(a[i] for i in S)
    return cnf(clauses)
def beta(x):
    return ''.join(map(str,x))+''.join(str(int(all(x[i] for i in S))) for S in subs)
P=cnf([[1,-1]]);T=cnf([[1,-1,1]])
def pad(n):
    b=next(b for b in range(8) if n>=33*b and (n-33*b)%24==0)
    return T*b+P*((n-33*b)//24)
L=480;R=1500;N=2220
# Source physically reads unit sign locations; all other symbols irrelevant
# to this finite source (only this explicit family is claimed).
positions=[len(A)+6,len(A)+len(cnf([[a[0]]]))+6,L+len(B)+6]
last=positions[-1]+1
states=[]
for p in range(last+1):
    r=sum(u<=p for u in positions)
    states.extend(('scan',p,b) for b in product((0,1),repeat=r))
states.extend(('out',b,j) for b in product((0,1),repeat=3) for j in range(1,v))
ids={s:i for i,s in enumerate(states)};q=len(states)
def tag_from_scan(b):return b[0],b[2],b[1]
def row(s,i,b,c):
    st=states[s]
    if st[0]=='scan':
        _,p,bits=st
        if i==0:return 0,b,c,2,1,1,1 # actual prefix 0
        if i==3:
            if len(bits)!=3:return q+1,b,c,1,1,1,0
            return ids[('out',bits,1)],b,c,1,1,1,1+int(beta(tag_from_scan(bits))[0])
        p=min(last,p+1);emit=0
        if p in positions:
            bits=bits+(2-i,)
            if p==positions[0]:emit=2 # true prefix final bit 1
        return ids[('scan',p,bits)],b,c,2,1,1,emit
    _,bits,j=st
    return (q if j==v-1 else ids[('out',bits,j+1)]),b,c,1,1,1,1+int(beta(tag_from_scan(bits))[j])
e=table(q,row);q,rs=read_table(e)
def history(G):
    raw=[0]+[int(b)+1 for b in G]+[3];i=s=0;out='';recs=[];chunk=''
    for t in range(1,(len(G)+2)**2+1):
        z0,_,_,di,dj,dk,x=rs[((s*4+raw[i])*3)*3]
        j=min(len(raw)-1,max(0,i+di-1))
        if x:out+=str(x-1);chunk+=str(x-1)
        if j!=i or z0>=q:recs.append(chunk);chunk=''
        i,s=j,z0
        if s>=q:break
    assert s==q and V(G,out) and ''.join(recs)==out
    return out,recs,t
def compile_compare(S,ell,m,beta):
    """Precomputed entry: None means reject; else new count and copy slice."""
    if ell+len(S)>m+len(beta):return None
    if any(S[j]!=beta[ell+j-m] for j in range(len(S)) if ell+j>=m):return None
    return ell+len(S),S[:min(len(S),max(0,m-ell))]
def execute(records,m,beta):
    ell=0;capture=''
    for S in records:
        E=compile_compare(S,ell,m,beta)
        if E is None:return None
        ell,copy=E;capture+=copy
    return capture if ell==m+len(beta) else None
seen=set();oldrows=0
for x in product((0,1),repeat=h):
    left=A+cnf([[a[i] if x[i] else -a[i]] for i in (0,2)])
    right=B+cnf([[a[1] if x[1] else -a[1]]])
    for shared in (False,True):
        rr=right+''.join(gate(j,shared) for j in range(J))
        G=left+pad(L-len(left))+rr+pad(R-len(rr))+pad(N-L-R)
        assert len(G)==N and parse(G)[1]==m+v
        expected='01'+beta(x)
        assert V(G,expected)
        # Exhaust all auxiliary assignments with tag fixed; uniqueness.
        good=[]
        for zz in product('01',repeat=J):
            cand='01'+''.join(map(str,x))+''.join(zz)
            if V(G,cand):good.append(cand)
        assert good==[expected]
        assert G not in seen;seen.add(G)
        out,recs,t=history(G);oldrows+=t
        assert out==expected and execute(recs,m,beta(x))=='01'
        # All possible exact two-record boundaries, including crossing prefix.
        for p in range(len(out)+1):
            assert execute([out[:p],out[p:]],m,beta(x))=='01'
        for p in range(m,len(out)):
            bad=out[:p]+str(1-int(out[p]))+out[p+1:]
            assert execute([bad],m,beta(x)) is None
        assert execute([out+'0'],m,beta(x)) is None
        assert execute([out[:-1]],m,beta(x)) is None
assert len(seen)==16
print('actual positive feature target layouts',len(seen),'exact width',N,'actual old rows',oldrows,'unique forced auxiliary values, all prefix overlaps and invalid suffix comparisons checked')
