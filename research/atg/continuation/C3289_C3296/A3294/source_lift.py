"""Actual ROOT3247 source-to-ST coordinate implication, native ER prefix.
Sparse listing omits only factors identically zero (known constant literals).
"""
from pathlib import Path
import sys,itertools
from collections import defaultdict
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C3281_C3288/A3286'))
sys.path.insert(0,str(D/'C3241_C3248/ROOT3247'))
from parity import Macro,State,raw,rup,encode_proof,parse_raw,build_seed
from seed import decode,check_er_native
import update3247 as U

def defs(M,x):return list(M.defs.get(x,M.defs.get(-x,())))
def unit(M,x,refs,split=()):return M.prove({x},list(refs)+[M.zz],split)

def source_dag(M,F,Dag,n):
    """Every constant assertion proved from gate rows and original source.
    Input y=1, extension tag t=0 are definitional signed constants."""
    P=M.P
    s={i:i+1 for i in range(n)};s[n]=M.one;s[Dag.t]=M.zero
    for op,w,a,b in Dag.gates:
        s[w]=(M.one if a else M.zero) if op=='const' else M.AND(s[a],s[b]) if op=='mul' else M.XOR(s[a],s[b])
    proof={Dag.zero:M.zz,Dag.one:M.zz}
    # Each Boolean constraint x²+x=0, then guard multiplication by h and 1.
    idx=5
    for x in range(Dag.n):
        a,b,c,d=Dag.gates[idx:idx+4];idx+=4
        assert a[0]=='mul' and a[2:]==(x,x) and b[0]=='add' and b[2:]==(a[1],x)
        z=s[b[1]];q=unit(M,-z,defs(M,s[a[1]])+defs(M,z),[s[x]])
        q2=unit(M,-s[c[1]],defs(M,s[c[1]])+[q])
        proof[d[1]]=unit(M,-s[d[1]],defs(M,s[d[1]])+[q2])
    prev=n;good=M.zz
    for i,C in enumerate(F):
        start=idx
        for l in sorted(C):idx+=1+(l>0)
        op,sat,a,b=Dag.gates[idx];assert op=='add';satlit=s[sat]
        local=[r for g in Dag.gates[start:idx+1] for r in defs(M,s[g[1]])]+[M.zz]
        cur=i;assert P.db[cur]==frozenset(C)
        if not C:cur=P.emit(('w',cur,{satlit}))
        else:
            for l in sorted(C):
                imp=M.prove({-l,satlit},local,[l])
                if l in P.db[cur]:
                    V=(P.db[cur]-{l})|(P.db[imp]-{-l})
                    cur=P.emit(('s',cur,imp,l,V))
            assert P.db[cur]=={satlit}
        op,g,a,b=Dag.gates[idx+1];assert (op,a,b)==('mul',prev,sat)
        good=unit(M,s[g],defs(M,s[g])+[cur,good]);prev=g;idx+=2
    a,b,c=Dag.gates[idx:idx+3]
    assert a[0]=='add' and a[3]==prev and b[0]=='mul' and c[0]=='mul'
    q=unit(M,-s[a[1]],defs(M,s[a[1]])+[good])
    q2=unit(M,-s[b[1]],defs(M,s[b[1]])+[q])
    proof[c[1]]=unit(M,-s[c[1]],defs(M,s[c[1]])+[q2])
    assert all((op!='const' or w in proof)for op,w,u,v in Dag.eqs)
    return s,proof

def geometry(M,R,s):
    """Exact A3254 literal CP factor placements, sparse only at constant zero."""
    ss={v:s[i]for i,v in R.central.items()};ss.update({v:s[i]for v,i in R.copies.items()})
    for i,j in R.auxiliaries:ss[i]=ss[j]
    a,b,c=R.dim;terms=[]
    for i,(rs,cs) in enumerate(R.matrices):
        terms.append(([(j,M.one)for j in rs],[(j,M.one)for j in cs],[(i,M.one)]+([]if ss[i]==M.zero else [(c-1,ss[i])])))
    for j,B in enumerate(R.blocks):
        def bit(x):return ss[x[1]]if isinstance(x,tuple)else M.one if x else M.zero
        A=[[bit(x)for x in row]for row in B]
        for l in range(2):
            x=[(3*j+i,A[i][l])for i in range(3)if A[i][l]!=M.zero]
            y=[(3*j+l,M.one)]+([]if A[l][2]==M.zero else [(3*j+2,A[l][2])])
            terms.append((x,y,[(c-1,M.one)]))
    assert len(terms)==R.k
    coords=defaultdict(list)
    for ell,(A,B,C)in enumerate(terms):
        for (i,u),(j,v),(h,w)in itertools.product(A,B,C):
            coords[(i*b+j)*c+h].append((ell,(u,v,w)))
    return ss,coords

def row_cert(M,R,ss,s,proof,cell,norm,z,b):
    a,d,c=R.dim;refs=[M.zz]+[i for w in M.chain(norm)[1:]for i in defs(M,w)]
    # All product monomial definitions: at most 3 mapped factors; local
    # normalized monomial may itself be a source DAG output. Include each.
    for p in norm:refs+=defs(M,p)
    ii=cell//(d*c);jj=(cell//c)%d;hh=cell%c
    split=[]
    if ii==jj and ii%3==2 and hh==c-1:
        t=ii//3;op,w,u,v=R.normalized[t]
        W=ss[w];split=[W]
        if op=='const':
            # Copies and central variables correspond to a literal DAG wire.
            rev={z:x for x,z in R.central.items()};rev.update(R.copies)
            k=rev[w];refs.append(proof[k])
        elif op in ('mul','add'):
            x,y=ss[u],ss[v];split += [x,y];refs+=defs(M,W)
        elif op=='eq':assert ss[u]==W
    else:
        # Off-diagonal/derivative coordinates must be pure constants after cancellation.
        assert all(p in (M.one,M.zero)for p in norm),(cell,norm)
    return unit(M,z if b else -z,refs,split)

def whole_sparse(F):
    Fraw=tuple(F)+(1,);P=State(Fraw);M=Macro(P)
    n,Dag=U.dag(F);R=U.ST.compile_system(Dag.eqs);s,proof=source_dag(M,parse_raw(Fraw),Dag,n)
    dag_records=len(P.records)
    ss,coords=geometry(M,R,s)
    # Every nonzero target coordinate occurs in the sparse product list.
    # Coordinates absent on both sides are identically zero (all omitted
    # monomial slots have a literal zero factor).
    targets={i for i,b in enumerate(R.T)if b}
    cells=sorted(set(coords)|targets)
    cache={};unitrefs={};maxsupport=0
    for cell in cells:
        L=[];W=[];eq=[]
        for slot,t in coords.get(cell,[]):
            x,y,e=M.product(t);L.append(x);W.append(y);eq.append(e)
        x,y,e=M.congruence(L,W,eq)
        norm,z,bc=M.normalize0(W);er=M.trans(x,y,z,e,bc)
        ref=row_cert(M,R,ss,s,proof,cell,norm,z,R.T[cell])
        unitrefs[cell]=rup(P,{x if R.T[cell] else -x},er+[ref])
        maxsupport=max(maxsupport,len(L))
    seed=encode_proof(P.records,next(iter(unitrefs.values())))
    Q=State(Fraw);rs,end=decode(seed)
    for row in rs:Q.emit(row)
    assert Q.db==P.db and 0<=end<len(Q.db)
    # Independently validate the entire emitted prefix on the deliberately
    # contradictory source fixture by appending its real unit resolution.
    if len(Q.db)>1 and P.db[0]=={1} and P.db[1]=={-1}:
        fail=P.emit(('s',0,1,1,set()));full=encode_proof(P.records,fail)
        assert check_er_native(Fraw,full)
        print('full native marked ER prefix plus original unit resolution',len(full),flush=True)
    print('actual SAT-hard ST core',R.dim,R.k,'source bits',len(Fraw),'literal cells',len(R.T),'active cells',len(cells),'active terms',sum(map(len,coords.values())),'max support',maxsupport,'DAG records',dag_records,'ER records',len(P.records),'seed bits',len(seed),flush=True)
    return M,R,s,proof,coords,unitrefs

def representative(F):
    n,Dag=U.dag(F);R=U.ST.compile_system(Dag.eqs);Fraw=tuple(F)+(1,)
    # Select actual normalized rows for const/add/mul/eq and last guard.
    a,b,c=R.dim;which={}
    T=State(Fraw);M=Macro(T);s,proof=source_dag(M,parse_raw(Fraw),Dag,n);ss,C=geometry(M,R,s)
    def active(i):return len(C.get(((3*i+2)*b+3*i+2)*c+c-1,[]))
    for i,e in enumerate(R.normalized):
        if e[0] not in which or active(i)>active(which[e[0]]):which[e[0]]=i
        if e[0]=='const' and e[2]==0:which['last_zero']=i
    for tag,i in which.items():
        cell=((3*i+2)*b+3*i+2)*c+c-1
        # Prepare source data and count active terms, then instantiate actual
        # one-cell D3218 verifier with exactly those literal product slots.
        T=State(Fraw);M=Macro(T);s,proof=source_dag(M,parse_raw(Fraw),Dag,n);ss,C=geometry(M,R,s)
        k=max(1,len(C.get(cell,[])));data={}
        def base(M):
            s,p=source_dag(M,parse_raw(Fraw),Dag,n);ss,C=geometry(M,R,s);data.update(s=s,proof=p,ss=ss)
            terms=[t for _,t in C.get(cell,[])]or[(M.zero,M.zero,M.zero)]
            assert len(terms)==k
            return [v for t in terms for v in t]
        def cert(M,_,norm,z,bit):return row_cert(M,R,data['ss'],data['s'],data['proof'],cell,norm,z,bit)
        seed,rawT,mp,refs,P,stats=build_seed((R.T[cell],),(1,1,1),k,Fraw,base,cert)
        Q=State(Fraw);rs,end=decode(seed)
        for row in rs:Q.emit(row)
        assert Q.db==P.db
        print('actual source-derived projected gate seed',tag,'cell',cell,'active/original slots',k,R.k,'raw/seed bits',len(rawT),len(seed),'exact rows',len(refs),'records',len(P.records),flush=True)

if __name__=='__main__':
    instances=[[[(0,1),(1,1)],[(0,0),(1,1)]],[[(0,1)],[(0,0)]]]
    for cs in instances:whole_sparse(U.N.encode_formula(cs))
    representative(U.N.encode_formula(instances[0]))
