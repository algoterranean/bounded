"""Compile concrete D3218 binary rank-one CNF mapped input rows to checked ER seed."""
from pathlib import Path
import sys,itertools
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C3265_C3272/A3270'))
sys.path.insert(0,str(D/'C3217_C3224/D3218'))
from pullback import State,pullback,parse_raw,encode_proof,check_er_native,decode
from rank_sat import Reduction,N

def raw(cs):
    return tuple(N.encode_formula([[(abs(x)-1,x>0) for x in sorted(set(c))] for c in cs]))+(1,)

def rup(P,C,refs):
    # No global search: unit propagate only supplied source occurrences.
    C=frozenset(C)
    if any(-x in C for x in C):return P.emit(('t',C))
    for i in refs:
        if P.db[i]<=C:
            return i if P.db[i]==C else P.emit(('w',i,C))
    env={abs(l):l<0 for l in C};forced=[]
    while True:
        go=False
        for i in refs:
            A=P.db[i]
            if any(abs(x) in env and env[abs(x)]==(x>0) for x in A):continue
            free=[x for x in A if abs(x) not in env]
            if not free:
                cur=i
                for v,r in reversed(forced):
                    if -v in P.db[cur]:
                        V=(P.db[cur]-{-v})|(P.db[r]-{v})
                        cur=P.emit(('s',cur,r,-v,V))
                assert P.db[cur]<=C
                return cur if P.db[cur]==C else P.emit(('w',cur,C))
            if len(free)==1:
                v=free[0];forced.append((v,i));env[abs(v)]=v>0;go=True;break
        if not go:raise ValueError(('local RUP',C,refs))

def source_rows(t,d):
    """Literal product-conjunction CNF in D3218 factor input coordinates."""
    a,b,c=d;rows=[];refs=[]
    for i,j,h in itertools.product(range(a),range(b),range(c)):
        p,q,r=i+1,a+j+1,a+b+h+1
        A=[[p],[q],[r]] if t[(i*b+j)*c+h] else [[-p,-q,-r]]
        refs.append(tuple(range(len(rows),len(rows)+len(A))))
        rows+=A
    return rows,refs

def compile_seed(t,d,source=None,base=None,row_occurrences=None,prior=None):
    R=Reduction(t,d,1,0b11);C=R.C;Traw=tuple(R.raw)+(1,)
    # D3218 binary rank one, no XOR between terms; product factors distinct.
    rows,rowrefs=source_rows(t,d)
    if source is None:
        rows += [[i,-i] for i in range(1,C.nb+1)] # preserve physical initial variable width
        Sraw=raw(rows);P=State(Sraw);mp=list(range(1,C.nb+1))
    else:
        Sraw=source;P=State(Sraw);mp=list(base)
        assert len(mp)==C.nb
        if prior is not None:
            rr,term=decode(prior)
            for r in rr:P.emit(r)
            assert 0<=term<len(P.db)
        assert all(0<abs(x)<=P.n for x in mp)
        rowrefs=list(map(tuple,row_occurrences))
        assert len(rowrefs)==len(t)
        template_refs=source_rows(t,d)[1]
        ml=lambda x:mp[x-1] if x>0 else -mp[-x-1]
        for desired,actual in zip(template_refs,rowrefs):
            assert len(desired)==len(actual)
            for u,v in zip(desired,actual):
                assert 0<=v<len(P.db) and P.db[v]==frozenset(ml(x)for x in rows[u])
    dep=[[] for _ in mp]
    first_new=len(P.db)
    # Constants through actual ER gate a AND not a. Negative output is true.
    z=P.n+1;i=P.emit(('e',z,1,-1))
    zero=P.emit(('s',i,i+1,1,{-z}))
    for op,w,a,b in C.gates:
        assert w==len(mp)
        if op=='c':mp.append(-z if a else z);dep.append([zero]);continue
        assert op=='a'
        v=P.n+1;i=P.emit(('e',v,mp[a],mp[b]))
        mp.append(v);dep.append(dep[a]+dep[b]+list(range(i,i+3)))
    # Map every original target clause occurrence, including unused-width tauts.
    refs=[]
    rowiter=iter(zip(R.outputs,rowrefs));output,pos=next(rowiter,(None,None))
    consumed=0
    for C0 in R.C.clauses:
        mapped=frozenset(mp[i] if s else -mp[i] for i,s in C0)
        if len(C0)==1 and output is not None and C0[0][0]==output[0] and C0[0][0]>=R.C.nb+2:
            assert C0[0][0]==output[0]
            refs.append(rup(P,mapped,list(pos)+dep[output[0]]))
            consumed+=1;output,pos=next(rowiter,(None,None))
        else:
            # Every gate clause is exact from genuine extension definitions.
            # Tautologies use native record; no original source rows needed.
            if any(-x in mapped for x in mapped):refs.append(P.emit(('t',mapped)))
            else:
                rr=[i for i in range(first_new,len(P.db)) if P.db[i]==mapped]
                assert rr, mapped
                refs.append(rr[0])
    assert consumed==len(t)
    assert all(P.db[i]==frozenset(mp[abs(l)-1] if l>0 else -mp[-l-1] for l in A)for A,i in zip(parse_raw(Traw),refs))
    seed=encode_proof(P.records,refs[0])
    return Sraw,seed,Traw,mp,refs,P,R

def target_refutation(Traw,R):
    # Explicit bounded rank-one demo only, not generic proof generation.
    T=State(Traw);gate_refs=range(len(T.db));v=R.C.nb
    leaves=[]
    for vals in itertools.product([0,1],repeat=v):
        C=[-(i+1) if b else i+1 for i,b in enumerate(vals)]
        leaves.append(rup(T,C,gate_refs))
    for i in reversed(range(v)):
        nxt=[]
        for a,b in zip(leaves[::2],leaves[1::2]):
            p=i+1;C=(T.db[a]-{p})|(T.db[b]-{-p})
            nxt.append(T.emit(('s',a,b,p,C)))
        leaves=nxt
    assert T.db[leaves[0]]==frozenset()
    out=encode_proof(T.records,leaves[0]);assert check_er_native(Traw,out)
    return out

if __name__=='__main__':
    totals=[0]*5
    for t,d in [((1,0,0,1),(2,2,1)),((0,1,1,0),(2,2,1)),((1,1,1,0),(2,2,1))]:
        S,seed,T,m,refs,P,R=compile_seed(t,d)
        proof=target_refutation(T,R)
        out=pullback(S,seed,T,proof,m,refs)
        assert out and check_er_native(S,out[0])
        v=[len(S),len(T),len(seed),len(proof),len(out[0])]
        totals=[a+b for a,b in zip(totals,v)]
        print(t,'source,target,seed,targetER,pulledER bits',v,'exact mapped rows',len(refs),'seed records',len(P.records))
    print('totals',totals)
    t=(1,0,0,1);d=(2,2,1);cs,ix=source_rows(t,d)
    stats=[0]*3
    for mp0 in [(1,1,2,2,3),(1,-1,2,-2,3),(1,1,-1,2,1)]:
        ml=lambda x:mp0[x-1] if x>0 else -mp0[-x-1]
        source=raw([list(map(ml,c)) for c in cs]+[[j,-j]for j in range(1,4)])
        S,seed,T,m,refs,P,R=compile_seed(t,d,source,mp0,ix)
        out=pullback(S,seed,T,target_refutation(T,R),m,refs)
        assert out and check_er_native(S,out[0]);stats[0]+=len(seed);stats[1]+=len(out[0]);stats[2]+=len(refs)
    print('three signed alias seeds/output bits/actual mapped rows',stats)

    for t in itertools.product([0,1],repeat=4):
        S,seed,T,m,refs,P,R=compile_seed(t,(2,2,1))
        for v in itertools.product([0,1],repeat=5):
            ev=all(any(v[abs(l)-1]==(l>0)for l in C)for C in parse_raw(S))
            assert ev==R.cp(v)
    print('all 16 binary 2x2 product patterns, 512 source and literal rank valuations')
