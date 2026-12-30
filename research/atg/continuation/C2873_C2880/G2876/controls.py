"""3CNF chain extension of ROOT minimally-UNSAT two-copy weighted count source."""
from pathlib import Path
import itertools,sys,collections
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2537_C2544/R2537'),str(base/'C2537_C2544/D2538'),str(base/'C2009_C2016/G2012')]
import native_prefix as R
import ef_signed as E
import outer as V
def raw(rows):return R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in rows])
def sat(rows,a):return all(any(bool(a[abs(l)])==(l>0) for l in c) for c in rows)
def canon(c):return tuple(sorted(c))
def build(F,n,r):
    m=len(F);blocks=[]; rows=[];owner={}
    k=2*n+1
    for copy,B in ((0,r),(1,r*(m+1))):
        for c in F:
            C=tuple((abs(l)+copy*n if l>0 else -(abs(l)+copy*n)) for l in c)
            for _ in range(B):
                t,s=k,k+1;k+=2
                clauses=[canon((-t,*C)),canon((-s,t))]+[canon((-s,-l)) for l in C]
                blocks.append((copy,C,t,s,clauses));rows+=clauses;owner[t]=owner[s]=copy
    J=len(blocks);assert J>=4
    ss=[b[3] for b in blocks]
    aa=list(range(k,k+J-3));k+=J-3
    assert len(aa)==J-3
    chain=[canon((ss[0],ss[1],aa[0]))]
    chain += [canon((-aa[i-1],ss[i+1],aa[i])) for i in range(1,len(aa))]
    chain += [canon((-aa[-1],ss[-2],ss[-1]))]
    rows+=chain
    owner.update({i:(i-1)//n for i in range(1,2*n+1)})
    return blocks,rows,chain,aa,owner,k-1
def chainval(a,aa,j):
    # jth chain clause uniquely 'broken': all auxiliary true before j, false after.
    for i,x in enumerate(aa):a[x]=int(i<j)
def controls_native(F,n,r):
    B,rows,chain,aa,owner,N=build(F,n,r);J=len(B);fraw=raw(rows)
    assert all(len(c)<=3 and len(set(map(abs,c)))==len(c) for c in rows)
    ss=[b[3] for b in B];Sindex={s:i for i,c in enumerate(chain) for s in c if s in ss}
    checks=0
    for i,(copy,C,t,s,cs) in enumerate(B):
        for j,deleted in enumerate(cs):
            a={x:0 for x in range(1,N+1)}
            a[s]=1;a[t]=int(j!=1);chainval(a,aa,Sindex[s])
            for l in C:a[abs(l)]=int(l<0)
            if j>=2:
                l=C[j-2];a[abs(l)]=int(l>0)
            reduced=rows.copy();reduced.remove(deleted)
            assert sat(reduced,a) and not sat(rows,a)
            assert V.val(raw(reduced),V.mark(tuple(a[x] for x in range(1,N+1))))
            checks+=1
    for j,deleted in enumerate(chain):
        a={x:0 for x in range(1,N+1)};chainval(a,aa,j)
        reduced=rows.copy();reduced.remove(deleted)
        assert sat(reduced,a) and not sat(rows,a)
        assert V.val(raw(reduced),V.mark(tuple(a[x] for x in range(1,N+1))))
        checks+=1
    p=R.ER(rows,N)
    for _,C,t,s,cs in B:
        q=canon((-s,*C));p.rup(q)
        for l in C:q=canon(tuple(x for x in q if x!=l));p.rup(q) if q not in p.idx else None
    # Each chain clause with negative selector units derives the aux unit.
    for i,c in enumerate(chain):
        out=() if i==len(chain)-1 else (aa[i],)
        if out not in p.idx:p.rup(out)
    rec,end=R.expand(p,p.idx[()]);er=R.encode_proof(rec,end)
    assert R.check_er_native(fraw,er)
    ef=E.convert(fraw,er);assert E.check_ef(fraw,ef);assert not E.check_ef(fraw,ef[:-1])
    print('3CNF minimal native fixture',N,'vars',len(rows),'clauses',checks,'deletion Val witnesses','ER/EF',len(er),len(ef))
# Dual numbers at z=0, exact literal clause polynomial derivative.
def plus(a,b):return a[0]+b[0],a[1]+b[1]
def times(a,b):return a[0]*b[0],a[0]*b[1]+a[1]*b[0]
def prod(ls):
    p=(1,0)
    for a in ls:p=times(p,a)
    return p
def one_minus(a):return 1-a[0],-a[1]
def clause(c,a):return one_minus(prod(one_minus(a[l]) if l>0 else a[-l] for l in c))
def valchoices(x,first):return [(0,1)] if x==first else [(0,0),(1,0)]
def summ(ls):
    a=(0,0)
    for b in ls:a=plus(a,b)
    return a
def contraction(F,n,r,first,pad_clause=None):
    B,rows,chain,aa,owner,N=build(F,n,r)
    data=[i for i in range(1,2*n+1) if i!=first]
    # Given data bits, local t/s guard factors sum over t, then chain dynamic program.
    def local(c,a):
        v=clause(c,a)
        if c==pad_clause:
            assert v in ((0,0),(1,0))
            # original clause true => both padding clauses true; false =>
            # product z(1-z). Other padding factors divided by global scale.
            return (1,0) if v[0] else (0,1)
        return v
    tot=(0,0)
    for bits in itertools.product((0,1),repeat=len(data)):
        a={i:(b,0) for i,b in zip(data,bits)}
        if 1<=first<=2*n:a[first]=(0,1)
        ws={}
        for _,C,t,s,cs in B:
            ws[s]={}
            for sv in valchoices(s,first):
                ws[s][sv]=summ(prod(local(c,{**a,t:tv,s:sv}) for c in cs) for tv in valchoices(t,first))
        # DP with single separator previous chain auxiliary.
        prev={None:(1,0)}
        for i,c in enumerate(chain):
            new={};out=aa[i] if i<len(aa) else None
            sel=[s for s in map(abs,c) if s in ws]
            for old,p in prev.items():
                for nxt in valchoices(out,first) if out is not None else [None]:
                    for flags in itertools.product(*(ws[s].keys() for s in sel)):
                        env={s:v for s,v in zip(sel,flags)}
                        if i:env[aa[i-1]]=old
                        if out is not None:env[out]=nxt
                        q=times(p,times(clause(c,env),prod(ws[s][v] for s,v in zip(sel,flags))))
                        new[nxt]=plus(new.get(nxt,(0,0)),q)
            prev=new
        tot=plus(tot,prev[None])
    assert tot[0]==0
    return tot[1]

def recover_all(F,n,r):
    B,rows,chain,aa,owner,N=build(F,n,r)
    m=len(F);b=2**r;truecount=sum(sat(F,dict(zip(range(1,n+1),x))) for x in itertools.product((0,1),repeat=n))
    recovered=[]
    for first in range(1,N+1):
        d=2*contraction(F,n,r,first)
        assert d>0 and d<=2**N
        digits=[]
        for i in range((m+1)**2):
            d,k=divmod(d,b);digits.append(k)
        assert d==0
        unaffected=1-owner[first] if first in owner else 0
        selected=sum(v for i,v in enumerate(digits) if (i%(m+1) if unaffected==0 else i//(m+1))==m)
        total=sum(digits)
        assert (2**n*selected)%total==0
        got=2**n*selected//total
        assert got==truecount
        recovered.append(got)
    print('actual dual coefficient + base-digit recovery',N,'first variables incl',len(aa),'chain auxiliaries, count',truecount)
# small enough fixture for actual full native EF; no digit no-carry claim at this r.
controls_native([(1,2)],2,2)
# exact contraction DP avoids enumerating exponentially many guard bits.
recover_all([(1,2)],2,12)
recover_all([(1,2),(-1,2)],2,14)
# Strict 3-distinct-literal refinement. Width2 implications each have own
# private padding bit. Native proof recovers base clause via one RUP step.
def strict_native(F,n,r):
    B,rows,chain,aa,owner,N=build(F,n,r)
    pads={};strict=[];k=N
    for c in rows:
        if len(c)==2:
            k+=1;pads[c]=k
            strict.extend((canon((*c,k)),canon((*c,-k))))
        else:strict.append(c)
    assert all(len(c)==3 and len(set(map(abs,c)))==3 for c in strict)
    ss=[b[3] for b in B];Sindex={s:i for i,c in enumerate(chain) for s in c if s in ss}
    checks=0
    for _,C,t,s,cs in B:
        for j,deleted in enumerate(cs):
            a={x:0 for x in range(1,k+1)};a[s]=1;a[t]=int(j!=1);chainval(a,aa,Sindex[s])
            for l in C:a[abs(l)]=int(l<0)
            if j>=2:l=C[j-2];a[abs(l)]=int(l>0)
            dl=[deleted] if deleted not in pads else [canon((*deleted,pads[deleted])),canon((*deleted,-pads[deleted]))]
            for z,delc in enumerate(dl):
                if deleted in pads:a[pads[deleted]]=z
                reduced=strict.copy();reduced.remove(delc)
                assert sat(reduced,a) and not sat(strict,a)
                assert V.val(raw(reduced),V.mark(tuple(a[i] for i in range(1,k+1))))
                checks+=1
    for j,deleted in enumerate(chain):
        a={x:0 for x in range(1,k+1)};chainval(a,aa,j)
        reduced=strict.copy();reduced.remove(deleted)
        assert V.val(raw(reduced),V.mark(tuple(a[i] for i in range(1,k+1))))
        checks+=1
    p=R.ER(strict,k)
    for c in pads:p.rup(c)
    for _,C,t,s,cs in B:
        q=canon((-s,*C));p.rup(q)
        for l in C:q=canon(tuple(x for x in q if x!=l));p.rup(q) if q not in p.idx else None
    for i,c in enumerate(chain):
        out=() if i==len(chain)-1 else (aa[i],)
        if out not in p.idx:p.rup(out)
    rec,end=R.expand(p,p.idx[()]);er=R.encode_proof(rec,end);fraw=raw(strict)
    assert R.check_er_native(fraw,er)
    ef=E.convert(fraw,er);assert E.check_ef(fraw,ef);assert not E.check_ef(fraw,ef[:-1])
    print('strict3 distinct minimal',k,'vars',len(strict),'clauses',checks,'all native deletion witnesses, ER/EF',len(er),len(ef))
strict_native([(1,2)],2,2)

# Every new padding variable first, after removing known factor 2^(P-1).
def recover_padding(F,n,r):
    B,rows,chain,aa,owner,N=build(F,n,r)
    m=len(F);b=2**r
    pads=[(copy,c) for copy,C,t,s,cs in B for c in cs if len(c)==2]
    count=sum(sat(F,dict(zip(range(1,n+1),x))) for x in itertools.product((0,1),repeat=n))
    for copy,c in pads:
        d=2*contraction(F,n,r,-1,pad_clause=c);assert d>0
        digits=[]
        for i in range((m+1)**2):d,k=divmod(d,b);digits.append(k)
        assert d==0
        total=sum(digits); unaffected=1-copy
        good=sum(v for i,v in enumerate(digits) if (i%(m+1) if unaffected==0 else i//(m+1))==m)
        assert 2**n*good==count*total
    print('strict3 new-padding first normalized exact derivatives',len(pads),'count',count)
recover_padding([(1,2)],2,12)
