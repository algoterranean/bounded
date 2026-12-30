from pathlib import Path
import sys, importlib.util, contextlib, io
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2113_C2120/Z2115'))
from affine_er import *
p=base/'C2105_C2112/A2109/syndrome.py';spec=importlib.util.spec_from_file_location('old_syndrome',p);M=importlib.util.module_from_spec(spec)
with contextlib.redirect_stdout(io.StringIO()):spec.loader.exec_module(M)

def eqs(V,s):return [(v,(s>>k)&1) for k,v in enumerate(V)]
def label(V,eq):
    a=dict(eq);return sum(a[v]<<k for k,v in enumerate(V))
def proof_solver(n,C,cap=8,A=None):
    A=ER(n,C) if A is None else A;P=A.P
    if not C:return 'yes',A.extend(0,True),A,None,{}
    U,T,adj,starts,rows,R,extra,local,H=M.structure(C)
    h=max(map(len,H));d=len(extra);B=1<<d
    st={'h':h,'defect':d,'pair_cases':0,'union_cases':0}
    if h+2*d>cap:return 'unknown',None,A,None,st
    def guard(E):return frozenset(-lit(A.form(v),b) for v,b in E)
    def inconsistent(E):return A.dead_guard(E)
    def transfer(E,F,r):
        # E is consistent and entails each literal equation of F.
        g=guard(E);z=guard(F);assert r is not None and P.lines[r]==z
        if z<=g:return weak(P,r,g)
        row=weak(P,r,z|g)
        for v,b in F:
            l=-lit(A.form(v),b)
            if l in g or l not in P.lines[row]:continue
            q=inconsistent(E+[(v,1-b)]);assert q is not None
            if P.lines[q]<=g:return weak(P,q,g)
            row=resolve(P,row,q,l)
        return weak(P,row,g)
    def eliminate(E,V,branch):
        # E is a consistent guard. Branch only on distinct remaining form IDs.
        g=guard(E)
        if taut(g):return None
        fixed=dict(E)
        J=tuple(sorted(set(V)-set(fixed)))
        result={}
        for z,a in assignments(J):
            F=E+list(a.items())
            if not consistent(F):r=inconsistent(F)
            else:r=branch(F)
            assert r is not None
            result[z]=weak(P,r,guard(F))
        for k in reversed(range(len(J))):
            result={z:resolve(P,result[z+(0,)],result[z+(1,)],A.form(J[k])) for z,_ in assignments(J[:k])}
        ans=result[()];assert P.lines[ans]==g
        return ans
    def run(i,parent,Eparent):
        children=[(j,E,run(j,i,E)) for j,E in adj[i] if j!=parent]
        S=list(local[i]);alpha_tables={}
        for alpha in range(1<<len(H[i])):
            Ea=eqs(H[i],alpha);reach={};dead={}
            for s in range(B):
                F=Ea+eqs(S,s);g=guard(F)
                hit=next((l for l in C[i] if consistent(F+[l])),None)
                if hit is not None:reach[s]=F+[hit]
                elif taut(g):dead[s]=None
                elif not consistent(F):dead[s]=inconsistent(F)
                else:dead[s]=A.dead_leaf(F,C[i],i)
            prev=list(S)
            for j,E,(CS,CT) in children:
                key=sum(((M.coeff(H[i],v)&alpha).bit_count()%2)<<k for k,v in enumerate(E))
                childR,childD=CT[key]
                nxt=[v^w for v,w in zip(prev,CS)];NR={};ND={}
                for c in range(B):
                    F=Ea+eqs(nxt,c);g=guard(F)
                    pair=next((a for a in reach if c^a in childR),None)
                    # Abstract prefix/child assignments may be globally
                    # incompatible until complete syndrome zero at root.
                    if pair is not None:NR[c]=reach[pair]+childR[c^pair];continue
                    if taut(g):ND[c]=None;continue
                    if not consistent(F):ND[c]=inconsistent(F);continue
                    def branch(G):
                        st['pair_cases']+=1
                        a=label(prev,G);b=c^a
                        if a not in reach:return transfer(G,Ea+eqs(prev,a),dead[a])
                        return transfer(G,eqs(E,key)+eqs(CS,b),childD[b])
                    ND[c]=eliminate(F,prev,branch)
                reach,dead,prev=NR,ND,nxt
            alpha_tables[alpha]=(reach,dead)
        S=list(local[i])
        for j,E,(CS,CT) in children:S=[v^w for v,w in zip(S,CS)]
        table={}
        groups={}
        for a in alpha_tables:
            key=sum(((M.coeff(H[i],v)&a).bit_count()%2)<<k for k,v in enumerate(Eparent))
            groups.setdefault(key,[]).append(a)
        J=list(Eparent)
        for v in H[i]:
            if len(basis(J+[v]))>len(J):J.append(v)
        assert len(J)==len(H[i]);free=J[len(Eparent):]
        for key in range(1<<len(Eparent)):
            RR={};DD={}
            for s in range(B):
                F=eqs(Eparent,key)+eqs(S,s);g=guard(F)
                ats=groups[key];aset=set(ats)
                chosen=next((a for a in ats if s in alpha_tables[a][0]),None)
                if chosen is not None:RR[s]=alpha_tables[chosen][0][s];continue
                if taut(g):DD[s]=None;continue
                if not consistent(F):DD[s]=inconsistent(F);continue
                def branch(G):
                    st['union_cases']+=1
                    u=label(J,G);a=sum(((M.coeff(J,v)&u).bit_count()%2)<<k for k,v in enumerate(H[i]));assert a in aset
                    return transfer(G,eqs(H[i],a)+eqs(S,s),alpha_tables[a][1][s])
                DD[s]=eliminate(F,free,branch)
            table[key]=(RR,DD)
        return S,table
    S,T=run(0,-1,());assert all(v==0 for v in S)
    R,D=T[0]
    if 0 in R:
        x=solution(R[0]);assert x is not None
        ans=A.extend(x,True)
        assert all(any(ans[abs(l)-1]==int(l>0) for l in c) for c in A.base)
        return 'yes',ans,A,None,st
    r=D[0]
    if P.lines[r]:
        r=resolve(P,r,A.refs(0)[0],A.form(0))
    assert not P.lines[r] and P.checked([frozenset()],[r])
    return 'no',None,A,r,st

def recognize(raw,width,n=None):
    # Every accepted parse is an exact canonical affine prefix plus actual
    # original clauses; no arbitrary unused raw bits or external annotation.
    # Width is a paid actual carrier length, not unchecked compact integer.
    raw=list(map(frozenset,raw))
    if any(any(l==0 or abs(l)>width for l in c) for c in raw):return None
    for k in range(width) if n is None else (n,):
        if not 0<=k<width or not raw or raw[0]!=frozenset((-(k+1),)):continue
        A=ER(k,[]);A.P=None
        t=1
        # Try all prefix endpoints, including prefixes before a matching gate.
        while True:
            inv={v:a for a,v in A.fid.items()}
            if A.next-1==width and all(all(abs(l) in inv for l in c) for c in raw[t:]):
                C=[[(inv[abs(l)],int(l>0)) for l in sorted(c)] for c in raw[t:]]
                if list(A.defs)==raw[:t]:
                    A.original=raw[t:];A.base=raw;A.initial_defs=t;A.initial_width=width;A.P=Proof(raw,[])
                    return k,C,A
            if t+4>len(raw):break
            matches=[]
            for a in A.fid:
                if not a:continue
                for b in A.fid:
                    if b.bit_count()!=1 or b<=a:continue
                    z=A.next
                    if a^b in A.fid:continue
                    if set(raw[t:t+4])==xor_clauses(A.fid[a],A.fid[b],z):matches.append(a^b)
            if len(set(matches))!=1:break
            A.form(matches[0])
            if list(A.defs)!=raw[:t+4]:break
            t+=4
    return None
