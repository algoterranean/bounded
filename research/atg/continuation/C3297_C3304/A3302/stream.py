"""Literal full-slot one-cell D3218 stream and actual exact ER occurrence refs.
No dense target raw allocation; every target gate/taut row enumerated.
"""
from pathlib import Path
import sys,itertools,hashlib
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C3289_C3296/A3294'))
from source_lift import *
from parity import Reduction
def template(k,bit):
    """Exact original binary one-cell Reduction, 1-based names."""
    nb=3*k;z=nb+1;o=nb+2; nxt=o
    yield ('const',z,0,None,[-z])
    yield ('const',o,1,None,[o])
    prod=[]
    for l in range(k):
        a,b,c=(3*l+1,3*l+2,3*l+3);p=nxt+1;q=nxt+2;nxt=q
        for w,x,y in ((p,a,b),(q,p,c)):
            for C in ([-w,x],[-w,y],[w,-x,-y]):yield ('a',w,x,y,C)
        prod.append(q)
    r=prod[0]
    for x in prod[1:]:
        w=nxt+1;nxt=w;a,b=r,x
        for C in ([a,b,-w],[a,-b,w],[-a,b,w],[-a,-b,-w]):yield ('x',w,a,b,C)
        r=w
    yield ('unit',r,bit,None,[r if bit else -r])
    for i in range(1,nxt+1):yield ('taut',i,None,None,[i,-i])

def stream_raw(k,bit):
    H=hashlib.sha256();n=0
    # Exact historical grammar, independently matched small actual Reduction.
    tok=[bytes(U.N.bits(i,3))for i in range(6)]
    for op,w,a,b,C in template(k,bit):
        raw=tok[0]+b''.join(tok[2 if l>0 else 3]+tok[4]*abs(l)+tok[5]for l in C)+tok[1]
        H.update(raw);n+=len(raw)
    H.update(b'\x01');return n+1,H.hexdigest()

def absolute(d,k,cell,local_index,row):
    """Exact original dense D3218 absolute clause/variable numbers for
    one selected coordinate, including shared constants and width-tauts."""
    a,b,c=d;stride=a+b+c;cells=a*b*c
    i=cell//(b*c);j=(cell//c)%b;h=cell%c
    nb=3*k;NB=k*stride;G=3*k-1;Q=10*k-3
    op,w,x,y,C=row
    def var(v):
        if v<=nb:
            l,r=divmod(v-1,3)
            return l*stride+(i,a+j,a+b+h)[r]+1
        if v<=nb+2:return NB+(v-nb)
        return NB+2+cell*G+(v-(nb+2))
    A=[var(abs(l))*(1 if l>0 else -1)for l in C]
    if op=='const':index=local_index
    elif op=='taut':index=2+cells*Q+var(w)-1
    else:index=2+cell*Q+(local_index-2)
    return index,A

def check_dense_indices():
    total=0
    for d,k in [((2,2,1),2),((2,1,2),3),((1,2,3),1)]:
        t=tuple(i%2 for i in range(d[0]*d[1]*d[2]));R=Reduction(t,d,k,0b11)
        actual=[[(i+1)*(1 if s else -1)for i,s in C]for C in R.C.clauses]
        for cell,b in enumerate(t):
            for idx,row in enumerate(template(k,b)):
                at,A=absolute(d,k,cell,idx,row);assert actual[at]==A;total+=1
    print('dense actual D3218 absolute occurrence identities',total,flush=True)

def check_template():
    for k in (1,2,4,8):
        for b in (0,1):
            R=Reduction((b,),(1,1,1),k,0b11)
            C=[tuple((i+1)*(1 if s else -1)for i,s in c)for c in R.C.clauses]
            assert C==[tuple(row[-1])for row in template(k,b)]
            z=bytes(R.raw+(1,));assert (len(z),hashlib.sha256(z).hexdigest())==stream_raw(k,b)
    print('actual D3218 ordered rows/physical raw stream matches',8,flush=True)

def triples(M,R,ss,cell):
    a,b,c=R.dim;i=cell//(b*c);j=(cell//c)%b;h=cell%c
    out=[]
    for l,(rs,cs) in enumerate(R.matrices):
        out.append((M.one if i in rs else M.zero,M.one if j in cs else M.zero,M.one if h==l else ss[l]if h==c-1 else M.zero))
    for l,B in enumerate(R.blocks):
        def bit(x):return ss[x[1]]if isinstance(x,tuple)else M.one if x else M.zero
        A=[[bit(x)for x in row]for row in B]
        for t in range(2):
            x=A[i-3*l][t] if 3*l<=i<3*l+3 else M.zero
            y=M.one if j==3*l+t else A[t][2]if j==3*l+2 else M.zero
            out.append((x,y,M.one if h==c-1 else M.zero))
    assert len(out)==R.k
    return out

def setup(F):
    n,Dag=U.dag(F);R=U.ST.compile_system(Dag.eqs);Fraw=tuple(F)+(1,)
    P=State(Fraw);M=Macro(P);s,p=source_dag(M,parse_raw(Fraw),Dag,n);ss,C=geometry(M,R,s)
    return Fraw,R,P,M,s,p,ss,C,{},{}
def full_cell(ctx,tag):
    Fraw,R,P,M,s,proof,ss,C,globalmap,globalrefs=ctx
    first=len(P.records)
    a,b,c=R.dim
    if tag=='last':
        i=max(i for i,e in enumerate(R.normalized)if e[0]=='const' and e[2]==0)
        cell=((3*i+2)*b+3*i+2)*c+c-1
    elif tag=='zero':
        # Actual literal coordinate containing no active product and zero T.
        cell=next(i for i,b in enumerate(R.T)if not b and i not in C)
    else:
        i=max((i for i,e in enumerate(R.normalized)if e[0]==tag),key=lambda i:len(C.get(((3*i+2)*b+3*i+2)*c+c-1,[])))
        cell=((3*i+2)*b+3*i+2)*c+c-1
    t=R.T[cell];T=triples(M,R,ss,cell)
    assert [(i,x)for i,x in enumerate(T)if M.zero not in x]==C.get(cell,[])
    mp=[0]+[v for tr in T for v in tr]
    # First pass builds actual source map and exact gate occurrence refs.
    refs=[];output_index=None
    rows=list(template(R.k,t));gate_cache={}
    for ri,(op,w,x,y,A)in enumerate(rows):
        if op=='const':assert w==len(mp);mp.append(M.one if x else M.zero);ref=M.zz
        elif op in ('a','x'):
            if w==len(mp):mp.append(M.AND(mp[x],mp[y])if op=='a'else M.XOR(mp[x],mp[y]))
            B=frozenset(mp[l]if l>0 else -mp[-l]for l in A)
            key=(mp[w],B)
            if key not in gate_cache:gate_cache[key]=M.prove(B,defs(M,mp[w]),[mp[x],mp[y]])
            ref=gate_cache[key]
        elif op=='unit':output_index=ri;ref=None
        else:
            v=mp[w];key=(v,frozenset((v,-v)))
            if key not in gate_cache:gate_cache[key]=P.emit(('t',{v,-v}))
            ref=gate_cache[key]
        refs.append(ref)
        if ref is not None:assert P.db[ref]==frozenset(mp[l]if l>0 else -mp[-l]for l in A)
    # Linear chronological congruence from full product/XOR chain to sparse.
    nb=3*R.k;o=nb+2
    active=[];W=[];eqs=[]
    old=None;sp=M.zero;equiv=None;skipped=0
    for l,tr in enumerate(T):
        target_term=o+2*l+2;p=mp[target_term]
        assert p==M.AND(M.AND(tr[0],tr[1]),tr[2])
        rawprod,canon,ee=M.product(tr);assert rawprod==p
        if M.zero in tr:
            assert canon==M.zero
            pzero=rup(P,{-p},ee+[M.zz]);skipped+=1
            sparse_new=sp
            if l==0:
                full=p;equiv=M.eq(full,sparse_new,[pzero,M.zz])
            else:
                # actual target XOR output, no synthetic raw gate id
                full=mp[o+2*R.k+l];assert full==M.XOR(old,p)
                equiv=M.eq(full,sparse_new,equiv+[pzero]+defs(M,full),[old,sp])
        else:
            active.append(p);W.append(canon);eqs.append(ee)
            sparse_new=M.XOR(sp,p)
            if l==0:
                full=p;equiv=M.eq(full,sparse_new,defs(M,sparse_new)+[M.zz],[p])
            else:
                full=mp[o+2*R.k+l];assert full==M.XOR(old,p)
                equiv=M.eq(full,sparse_new,equiv+defs(M,full)+defs(M,sparse_new),[old,sp,p])
        old=full;sp=sparse_new
    x,y,e=M.congruence(active,W,eqs);assert x==sp
    norm,z,bc=M.normalize0(W);er=M.trans(x,y,z,e,bc)
    ref=row_cert(M,R,ss,s,proof,cell,norm,z,t)
    active_unit=rup(P,{sp if t else -sp},er+[ref])
    full_unit=rup(P,{full if t else -full},equiv+[active_unit])
    refs[output_index]=full_unit
    for row,ref in zip(rows,refs):
        assert P.db[ref]==frozenset(mp[l]if l>0 else -mp[-l]for l in row[-1])
    seed=encode_proof(P.records,full_unit);Q=State(Fraw);rr,end=decode(seed)
    for row in rr:Q.emit(row)
    assert Q.db==P.db and Q.db[end]=={full if t else -full}
    rawsize,sha=stream_raw(R.k,t)
    # For the actual unallocated original dense checker, bind each selected
    # occurrence's exact absolute ordinal and original variable IDs. All cells
    # share one source DB, one original global variable/occurrence map.
    for i,row in enumerate(rows):
        if row[0]=='taut':
            _,A=absolute(R.dim,R.k,cell,i,row)
            v=A[0];l=row[1]
            if v in globalmap:assert globalmap[v]==mp[l]
            globalmap[v]=mp[l]
    absolute_refs=[]
    for i,(row,ref) in enumerate(zip(rows,refs)):
        at,A=absolute(R.dim,R.k,cell,i,row)
        assert P.db[ref]==frozenset(globalmap[l]if l>0 else -globalmap[-l]for l in A)
        if at in globalrefs:
            assert P.db[globalrefs[at]]==P.db[ref];ref=globalrefs[at]
        else:globalrefs[at]=ref
        absolute_refs.append((at,ref))
    assert len({i for i,_ in absolute_refs})==len(rows)
    absH=hashlib.sha256()
    for i,ref in absolute_refs:absH.update(f'{i}:{ref};'.encode())
    print('actual dense absolute occurrences range',min(i for i,_ in absolute_refs),max(i for i,_ in absolute_refs),'unit ordinal',absolute_refs[output_index][0],'reference digest',absH.hexdigest(),'cumulative unique refs',len(globalrefs),flush=True)
    print('actual full original slots',tag,cell,R.k,'omitted-certified',skipped,'active',len(active),'raw streamed bits',rawsize,'sha',sha,'exact occurrences',len(rows),'new ER records',len(rr)-first,'cumulative ER records',len(rr),'seed bits',len(seed),'seed sha',hashlib.sha256(seed).hexdigest(),flush=True)
if __name__=='__main__':
    check_template();check_dense_indices()
    F=U.N.encode_formula([[(0,1),(1,1)],[(0,0),(1,1)]])
    ctx=setup(F)
    for tag in ('add','last','zero'):full_cell(ctx,tag)
