from itertools import product
from pathlib import Path
import importlib.util,sys,contextlib,io
p=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("mixed1674",p)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A
with contextlib.redirect_stdout(io.StringIO()):sp.loader.exec_module(A)
def C(*l):return frozenset(l)
def taut(c):return any(-x in c for x in c)
def pure_side(c,m):
    s={abs(x)<=m for x in c}
    assert len(s)<=1
    return next(iter(s)) if s else None
def fixture(m):
    base=[C(i) for i in range(1,m+1)]+[C(m+1)]+[C(-(m+i),m+i+1) for i in range(1,m)]+[C(-2*m)]
    rows=list(base);pf=[];defs=[];subs={}
    for i in range(1,m+1):
        g=2*m+i;h=i;v=m+i;ids=tuple(range(len(rows),len(rows)+3))
        rows += [C(-g,h),C(-g,v),C(g,-h,-v)];pf.append(["e",h,v]);defs.append(ids)
        subs[g]=([C(h),C(v)],[C(-h,-v)])
    def resolve(i,j,l):
        assert l in rows[i] and -l in rows[j]
        k=len(rows);rows.append((rows[i]-{l})|(rows[j]-{-l}));pf.append(["r",i,j,l]);return k
    vrow=m
    for i in range(1,m+1):
        a,b,c=defs[i-1];g=2*m+i;v=m+i
        x=resolve(i-1,c,i);grow=resolve(vrow,x,v)
        if i<m:
            y=resolve(grow,b,g);vrow=resolve(y,m+i,v)
        else:
            ng=resolve(b,2*m,v);resolve(grow,ng,g)
    assert not rows[-1] and A.check_er(2*m,base,pf)
    return base,rows,pf,subs
def expand(c,subs):
    groups=[]
    for l in sorted(c):
        if abs(l) in subs:groups.append(subs[abs(l)][int(l<0)])
        else:groups.append([C(l)])
    return {frozenset().union(*parts) for parts in product(*groups)}
def simulate(m):
    base,rows,pf,subs=fixture(m);pr=list(base);proof=[];maps=[]
    for c in base:maps.append({c:len(maps)})
    def derive(L,i,R,j,p,T):
        assert T<=(L-{p})|(R-{-p}) or (L-{p})|(R-{-p})<=T
        if taut(T):return None
        if i is None:
            assert j is not None and pr[j]<=T;return j
        if j is None:
            assert pr[i]<=T;return i
        if p not in pr[i]:
            assert pr[i]<=T;return i
        if -p not in pr[j]:
            assert pr[j]<=T;return j
        S=(pr[i]-{p})|(pr[j]-{-p})
        assert S<=T and pure_side(pr[i],m)==pure_side(pr[j],m)
        k=len(pr);pr.append(S);proof.append(["r",i,j,p]);return k
    for st in pf:
        if st[0]=="e":
            for _ in range(3):
                c=rows[len(maps)];ex=expand(c,subs);assert all(taut(t) for t in ex)
                maps.append({t:None for t in ex})
            continue
        i,j,p=st[1:];out={};cur=rows[len(maps)]
        for a,b in product(expand(rows[i]-{p},subs),expand(rows[j]-{-p},subs)):
            T=a|b
            if taut(T):out[T]=None;continue
            if abs(p) not in subs:
                L=a|{p};R=b|{-p}
                out[T]=derive(L,maps[i][L],R,maps[j][R],p,T);continue
            co1,co2=subs[abs(p)][::1 if p>0 else -1]
            vs=sorted({abs(l) for c in co1+co2 for l in c})
            blocked=[]
            for bits in product((0,1),repeat=len(vs)):
                truth=dict(zip(vs,bits))
                def false(c):return all(truth[abs(l)]!=(l>0) for l in c)
                block=T|{v if not b else -v for v,b in zip(vs,bits)}
                bad=next((c for c in co1 if false(c)),None)
                if bad is not None:idx=maps[i][a|bad]
                else:
                    bad=next(c for c in co2 if false(c));idx=maps[j][b|bad]
                if taut(block):idx=None
                else:assert idx is not None and pr[idx]<=block
                blocked.append((block,idx))
            for v in reversed(vs):
                new=[]
                for k in range(0,len(blocked),2):
                    L,aidx=blocked[k];R,bidx=blocked[k+1];target=(L-{v})|(R-{-v})
                    new.append((target,derive(L,aidx,R,bidx,v,target)))
                blocked=new
            assert len(blocked)==1
            cc,k=blocked[0];assert k is not None and pr[k]<=T
            out[T]=k
        assert set(out)==expand(cur,subs)
        maps.append(out)
    empty=maps[-1][C()];assert empty is not None and not pr[empty]
    assert A.check_er(2*m,base,proof)
    # Extract pure V ancestor slice, renumber actual original raw F clauses.
    wanted=set()
    def trace(i):
        if i in wanted:return
        wanted.add(i)
        if i>=len(base):
            st=proof[i-len(base)];trace(st[1]);trace(st[2])
    trace(empty)
    assert all(i>=m for i in wanted)
    VF=[frozenset(l-m if l>0 else l+m for l in c) for c in base[m:]]
    ren={i:i-m for i in range(m,len(base))};vp=[]
    for i in sorted(wanted):
        if i<len(base):continue
        st=proof[i-len(base)];ren[i]=len(VF)+len(vp)
        l=st[3];vp.append(["r",ren[st[1]],ren[st[2]],l-m if l>0 else l+m])
    assert A.check_er(m,VF,vp)
    return len(pf),len(proof),len(vp),max(len(d) for d in maps)
orig=expanded=vs=mx=0
for m in (1,2,3,4,8,16,32,64,128):
    a,b,c,d=simulate(m);orig+=a;expanded+=b;vs+=c;mx=max(mx,d)
# Pure side modular residue predicate factored into two actual residues; full truth-table substitution.
mod=0
for p,h in [(2,1),(2,2),(2,3),(3,1),(3,2)]:
    q=p**h;b=(q-1).bit_length()
    def bits(v):return tuple((v>>j)&1 for j in range(b))
    for t in range(q):
        D=range(2*b);rows=list(product((0,1),repeat=2*b))
        def pred(w):
            a=sum(x<<j for j,x in enumerate(w[:b]));c=sum(x<<j for j,x in enumerate(w[b:]))
            return a<q and c<q and (a+c)%q==t
        P=[C(*(j+1 if not x else -(j+1) for j,x in enumerate(w))) for w in rows if not pred(w)]
        Q=[C(*(j+1 if not x else -(j+1) for j,x in enumerate(w))) for w in rows if pred(w)]
        assert len(P)+len(Q)==len(rows)
        for w in rows:
            check=lambda cs:all(any(w[abs(l)-1]==int(l>0) for l in c) for c in cs)
            assert check(P)==pred(w) and check(Q)==(not pred(w));mod+=1
print(f"many-cross actual ER original steps {orig}; checked expanded resolution steps {expanded}; checked pure V proof steps {vs}; max per-row expansion {mx}; mixed modular truth-table controls {mod}")
