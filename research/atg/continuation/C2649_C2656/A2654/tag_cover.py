"""Actual mixed-place selector-cover tag collision proof; no global SAT solver."""
from pathlib import Path
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
old=C/'C2641_C2648/ROOT2647/controls.py'
ns={'__file__':str(old),'__name__':'mixed'};exec(compile(old.read_text(),str(old),'exec'),ns)
globals().update({k:ns[k] for k in ('Q','Compiler','source','args_for','budgets','holds','ext_bits','raw','check_er_native','encode_proof','parse_raw')})
old=C/'C2641_C2648/A2646/cover_receipts.py'
ns={'__file__':str(old)};exec(compile(old.read_text().split('fixtures=[',1)[0],str(old),'exec'),ns)
# Restrict every RUP scan to explicit local dependencies. No global first-copy
# inconsistency shortcut, even when the source itself is unit-refutable.
from inspect import getsource
base=ns['RUP']
# Reimplement the native RUP scan from A2646 with an explicit allowlist.
class LocalRUP(base):
    allowed=None
    def prove(self,C):
        C=frozenset(C)
        if C in self.seen and (self.allowed is None or self.seen[C] in self.allowed):return self.seen[C]
        if any(-x in C for x in C):return self.add(C,('t',sorted(C)))
        self.rups+=1;env={abs(x):x<0 for x in C};trail=[];conf=None
        def state(x):return None if abs(x) not in env else env[abs(x)]==(x>0)
        while conf is None:
            new=False
            for j in sorted(self.allowed if self.allowed is not None else range(len(self.db))):
                D=self.db[j];self.scans+=1
                if any(state(x) is True for x in D):continue
                un=[x for x in D if state(x) is None]
                if not un:conf=j;break
                if len(un)==1:
                    v=un[0];env[abs(v)]=v>0;trail.append((v,j));new=True
            if not new and conf is None:raise AssertionError(('local-only RUP failed',sorted(C)))
        i=conf;cur=self.db[i]
        for v,j in reversed(trail):
            if -v not in cur:continue
            D=self.db[j];nxt=(cur-{-v})|(D-{v})
            i=self.add(nxt,('s',i,j,-v,sorted(nxt)));cur=self.db[i]
            if self.allowed is not None:self.allowed.add(i)
        assert cur<=C
        if cur!=C:i=self.add(C,('w',i,sorted(C)))
        if self.allowed is not None:self.allowed.add(i)
        return i
    def restrict(self,ids):self.allowed=set(ids)


def structure(n2,n3,menus2,menus3):
    # index 0 in each block is a reference, not unused: slots constrain
    # selected coordinate to its reference, both are present in equations.
    E=[];r=0;data=[];meta=[]
    for n,menus,p in ((n2,menus2,2),(n3,menus3,3)):
        assigned=[]
        for S in menus:
            assert len(S) and len(S)==len(set(S)) and min(S)>=1 and max(S)<n
            qs=list(range(r,r+len(S)));r+=len(S);assigned.append((S,qs,len(E)))
            E.append((2,[(1,())]+[(1,(q,)) for q in qs]))
            for i,q in enumerate(qs):
                for z in qs[i+1:]:E.append((2,[(1,(q,z))]))
        covers=[]
        for i in range(1,n):
            row=[q for S,qs,_ in assigned for j,q in zip(S,qs) if j==i]
            assert row;covers.append((row,len(E)))
            # product of (1+q) is zero iff selected by some slot, fixed occurrence.
            from itertools import combinations
            E.append((2,[(1,t) for j in range(len(row)+1) for t in combinations(row,j)]))
        data.append((assigned,covers))
    for p,off,(assigned,covers) in ((2,r,data[0]),(3,r+n2,data[1])):
        for S,qs,first in assigned:
            meta.append((first,len(E)))
            E.append((p,[(c,(q,i)) for j,q in zip(S,qs) for c,i in ((1,off+j),(-1,off))]))
    return E,r,data,meta

def collision(E,r,n2,n3,tag):
    w=n2+2*n3;c=Compiler(r+2*w)
    ranges=[];valid=[]
    for j in range(2):
        args=args_for(r,n2,n3,r+j*w);ids=[];v=[]
        for a in args[r+n2:]:v.append(len(c.F));c.F.append([(a[0],0),(a[1],0)])
        valid.append(v)
        for p,t in E:
            start=len(c.F);c.equation(p,t,args);ids.append(set(range(start,len(c.F))))
        ranges.append(ids)
    tagStart=len(c.F)
    for j in tag:
        x=r+j;y=r+w+j;c.F.extend([[(x,0),(y,1)],[(x,1),(y,0)]])
    diffStart=len(c.F);ds=[c.xor(r+j,r+w+j) for j in range(w)];c.F.append([(z,1) for z in ds])
    return c,c.finish(),ds,ranges,valid,set(range(tagStart,diffStart)),set(range(diffStart,len(c.F)))

def verify(E,r,n2,n3,tag,F,G,p):
    assert n2>=2 and n3>=2 and len(set(tag))==len(tag)
    assert all(0<=i<n2+2*n3 for i in tag)
    k,j=budgets(E,r,n2,n3)
    return (2**len(tag)<2**k*3**j and source(E,r,n2,n3)[1]==F
            and collision(E,r,n2,n3,tag)[1]==G and check_er_native(G,p))

def indices(n2,p,i):
    return [i] if p==2 else [n2+2*i,n2+2*i+1]

def prove(n2,n3,menus2,menus3):
    E,r,data,meta=structure(n2,n3,menus2,menus3);T=(0,n2,n2+1)
    _,F=source(E,r,n2,n3);c,G,ds,ranges,valid,tagClauses,diffClauses=collision(E,r,n2,n3,T);P=LocalRUP(G);w=n2+2*n3;eqids=set();metaMap=dict(meta)
    for block,(assigned,covers) in enumerate(data):
        p=block+2
        # Coverage always derived from its local label equation.
        coverIDs=[]
        for row,idx in covers:
            P.restrict(ranges[0][idx]);coverIDs.append(P.prove(tuple(q+1 for q in row)))
        for copy in range(2):
            physical=lambda i:[r+copy*w+j+1 for j in indices(n2,p,i)]
            localIDs={}
            for S,qs,first in assigned:
                idx=metaMap[first]
                scope=set().union(*(ranges[copy][i] for i in range(first,first+1+len(qs)*(len(qs)-1)//2)),ranges[copy][idx],set(valid[copy]))
                local=set(q+1 for q in qs)|set(v for i in [0]+list(S) for v in physical(i))
                for i,q in zip(S,qs):
                    for x,z in zip(physical(i),physical(0)):
                        for C in [(-q-1,-x,z),(-q-1,x,-z)]:
                            P.restrict(scope);P.split(C,sorted(local-{abs(v) for v in C}))
                            localIDs.setdefault(i,set()).add(P.seen[frozenset(C)])
            for i,(row,_) in enumerate(covers,1):
                P.restrict(localIDs[i]|{coverIDs[i-1]})
                for x,z in zip(physical(i),physical(0)):
                    eqids.add(P.prove((-x,z)));eqids.add(P.prove((x,-z)))
    # Pair tag equality plus local functionality gives every hidden bit equal.
    P.restrict(eqids|tagClauses|diffClauses)
    for j,d in enumerate(ds):
        x=r+j+1;z=r+w+j+1;d+=1
        P.prove((-x,z));P.prove((x,-z));P.prove((-d,x));P.prove((-d,-x));P.prove((-d,))
    proof=P.finish();assert check_er_native(G,proof)
    return E,r,F,G,proof,P,T,data

if __name__=='__main__':
    for neg in (True,False):
        m=[(1,2)]*(1 if neg else 2)
        E,r,F,G,p,P,T,data=prove(3,3,m,m)
        k,j=budgets(E,r,3,3);assert (k,j)==(2 if neg else 1,1)
        assert verify(E,r,3,3,T,F,G,p)==neg
        if not neg:
            y=[0]*r
            for assigned,covers in data:
                for i,(_,qs,_) in enumerate(assigned):y[qs[i]]=1
            actual=source(E,r,3,3);vals=[]
            for a,b in product(range(2),range(3)):
                s=tuple(y)+(a,)*3+(b,)*3;assert holds(E,s)
                v=ext_bits(s,r,3);assert Q.val(F,Q.mark(actual[0].extend(v)));vals.append(tuple(v[r+i] for i in T))
            assert len(set(vals))==6
        print('negative',neg,'divisor',2**k*3**j,'tagCap',2**len(T),'source',len(F),'collision',len(G),'proof',len(p),'RUP',P.rups,'records',len(P.records),'scans',P.scans,flush=True)
    # A distinct negative row obtained by reversing the literal binary menu.
    A=prove(3,3,[(1,2)],[(1,2)]);B=prove(3,3,[(2,1)],[(1,2)])
    def row(A):
        E,r,F,G,p,P,T,data=A;return (E,r,F,G,p,T)
    rows=list(map(row,(A,B)));assert rows[0][2]!=rows[1][2]
    def family(Fs):
        z=[[]]
        for f in reversed(Fs):
            k=max((i+1 for cl in f+z for i,b in cl),default=0)
            z=[[(k,1)]+cl for cl in f]+[[(k,0)]+cl for cl in z]+[[(k,1),(k,0)]]
        return z
    def residual(rows):
        Fs=[source(E,r,3,3)[0].F for E,r,F,G,p,T in rows]
        return raw(Fs[0] if len(Fs)==1 else family(Fs))
    def roster(R,rows):
        return all(verify(E,r,3,3,T,F,G,p) for E,r,F,G,p,T in rows) and residual(rows)==R
    R=residual(rows);assert roster(R,rows) and roster(rows[0][2],rows[:1])
    assert not roster(R[:-1]+bytes([1-R[-1]]),rows)
    print('distinct native mixed-tag BRCP negative rows',len(rows),'literal residual bits',len(R),'singleton and tampered residual checked',flush=True)
