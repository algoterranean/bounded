"""Global public-output, shared-seed PC certificate reused across all y.
Actual bounded-width raw CNFs and checked sparse PC records."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2889_C2896'/'R2889'))
import pc_seed as P
N,Q=P.N,P.Q
one,var=P.one,P.var

def graph_clause(vs,f):
    return [list(zip(vs,map(lambda x:not x,bs))) for bs in product((False,True),repeat=len(vs)) if not f(*bs)]

def build(n,h,g):
    w=n+g; k=n-h
    Y=range(2*w,2*w+k); S=range(2*w+k,2*w+n)
    H=[]; eq=[[],[]]
    def add(cs):
        z=list(range(len(H),len(H)+len(cs)));H.extend(cs);return z
    for j in (0,1):
        for i in range(n):
            x=j*w+i
            if i==0:vs=[x,Y[i]]; f=lambda a,b:a==b
            elif i<k:vs=[x,x-1,Y[i]]; f=lambda a,b,c:(a^b)==c
            else:vs=[x,S[i-k]]; f=lambda a,b:a==b
            eq[j].append(add(graph_clause(vs,f)))
        for i in range(n,w):add([[(j*w+i,True),(j*w+i,False)]])
    A=H[:len(H)//2]
    qs=list(range(2*w+n,2*w+3*n))
    ts=qs[:1]+list(range(2*w+3*n,2*w+5*n-1))
    links=[]
    for i in range(n):
        for b in (False,True):
            q=qs[2*i+int(b)]
            links.append(add([[(q,False),(i,b)],[(q,False),(w+i,not b)]]))
    gates=[]
    for j in range(1,len(qs)):
        gates.append(add(graph_clause([ts[j],ts[j-1],qs[j]],lambda a,b,c:a==(b or c))))
    last=add([[(ts[-1],True)]])[0]
    ax=[P.clausepoly(c) for c in H]
    proof=[('a',i,p) for i,p in enumerate(ax)]
    def xx(a,b):
        proof.append(('x',a,b,proof[a][-1]^proof[b][-1]));return len(proof)-1
    def mm(a,v):
        proof.append(('m',a,v,P.mul(proof[a][-1],v)));return len(proof)-1
    def sumids(ids):
        cur=ids[0]
        for z in ids[1:]:cur=xx(cur,z)
        return cur
    D=[]
    for i in range(n):
        a=sumids(eq[0][i]);b=sumids(eq[1][i]);c=xx(a,b)
        if 0<i<k:c=xx(c,D[-1])
        assert proof[c][-1]==var(i)^var(w+i);D.append(c)
    qzero=[]
    for j,(a,b) in enumerate(links):
        c=xx(xx(a,b),mm(D[j//2],qs[j]))
        assert proof[c][-1]==var(qs[j]);qzero.append(c)
    tzero=qzero[0]
    for j,ids in enumerate(gates,1):
        r=sumids(ids)
        # wrong OR assignment indicators sum to t + prev + q + prev*q.
        r=xx(xx(xx(r,tzero),qzero[j]),mm(qzero[j],ts[j-1]))
        assert proof[r][-1]==var(ts[j]);tzero=r
    xx(tzero,last);P.verify(ax,proof)
    return A,H,ax,proof,w,Y,S,qs,ts

def extract(ax,proof,w,Y,S,qs,ts,y,s):
    got=[];rec=0
    for i in range(len(qs)//2):
        rr=dict(zip(Y,y))|dict(zip(S,s))|{q:False for q in qs}
        rr[qs[2*i]]=True
        flag=False
        for q,t in zip(qs,ts):
            flag|=rr[q];rr[t]=flag
        a1,r1=P.restrict(ax,proof,rr)
        sides=[[],[]]
        for p in a1:
            if not p:continue
            vs={v for mon in p for v in mon}
            if not vs:sides[0].append(p);continue
            z=0 if max(vs)<w else 1
            assert all(v//w==z for v in vs);sides[z].append(p)
        found=[]
        for j in (0,1):
            vset=set(range(j*w,(j+1)*w))
            support={tuple(v for v in m if v in vset) for row in r1 for m in row[-1]}
            ans,pp=P.saturate(sides[j],support,vset)
            rec+=len(pp);found.append(ans)
        assert sum(found)==1
        got.append(found[0]) # left impossible => 1
    return got,rec

total=[0]*6
for n,h,g in [(3,0,1),(4,1,2),(5,2,1)]:
    A,H,ax,proof,w,Y,S,qs,ts=build(n,h,g)
    rawU=N.encode_formula(H);assert not N.raw_verify(rawU,[False]*(max(ts)+1))
    proofnum=len(proof);mon=sum(len(row[-1]) for row in proof)
    nt=0;cnt=0;bs=0;qc=0
    for y in product((False,True),repeat=len(Y)):
        for s in product((False,True),repeat=h):
            got,r=extract(ax,proof,w,Y,S,qs,ts,y,s)
            exp=[y[0]]
            for yy in y[1:]:exp.append(exp[-1]^yy)
            exp+=s
            assert got==exp;nt+=1;cnt+=r
            # Literal single-copy formula: specialize all public parameters;
            # actual source witness includes free hidden bits, completed with either value.
            rr=dict(zip(Y,y))|dict(zip(S,s))
            F=[]
            for c in A:
                if any(v in rr and rr[v]==b for v,b in c):continue
                F.append([(v,b) for v,b in c if v not in rr])
            raw=N.encode_formula(F)
            for hidden in [(False,)*g,(True,)*g]:
                assert N.raw_verify(raw,got+list(hidden));bs+=1
            if nt==1:
                code=N.serialize((N.Row(1,(0,)*5+(1,)*6),)*972,1,5)
                q,tab=N.parse(code,5)
                M=N.Machine(raw,5,q,lambda st,a,b:tab[N.scan_index(st,a,b)])
                hist=[Q.snap(M)];M.step();hist.append(Q.snap(M))
                rec=Q.build(code,raw,hist,1,got+[False]*g)
                assert Q.check_q(code,Q.mark(raw),Q.mark([1]),Q.mark(()),rec);qc+=1
    print('global n,h,g',n,h,g,'raw U bits',len(rawU),'PC lines',proofnum,'monomials',mon,
          'fixed public restrictions',nt,'side derivation records',cnt,'native Val checks',bs,'actual Q',qc)
    vals=[len(rawU),proofnum,mon,nt,cnt,bs+1]
    total=[x+y for x,y in zip(total,vals)]
print('new totals raw bits, global PC lines, monomials, public fibers, projected side records, native raw checks',total,'actual Q',3)
