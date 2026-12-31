"""Native marked ER syntactic substitution under arbitrary signed wire map.
Input seed is a genuine checked source prefix with occurrence references.
No proof soundness or SAT oracle inside converter."""
from pathlib import Path
import sys
D=Path(__file__).resolve().parents[2];sys.path.insert(0,str(D/'C2537_C2544/R2537'))
from native_prefix import Decode,encode_proof,parse_raw,check_er_native
def decode(word):
    D=Decode(word);m=D.nat()
    if m>D.N-D.i:raise ValueError('count')
    out=[]
    for _ in range(m):
        t=D.nat()
        if t==0:out.append(('e',D.nat(),D.lit(),D.lit()))
        elif t==1:out.append(('t',D.clause()))
        elif t==2:out.append(('s',D.nat(),D.nat(),D.lit(),D.clause()))
        elif t==3:out.append(('w',D.nat(),D.clause()))
        else:raise ValueError('tag')
    last=D.nat()
    if not D.done():raise ValueError('trailing')
    return out,last
class State:
    def __init__(self,raw):
        self.db=parse_raw(raw);self.n=max((abs(x)for c in self.db for x in c),default=0)
        self.records=[]
    def emit(self,row):
        tag=row[0];i=len(self.db)
        if tag=='e':
            _,z,a,b=row
            if z!=self.n+1 or not(0<abs(a)<=self.n and 0<abs(b)<=self.n):raise ValueError('fresh')
            self.n=z;self.db += [frozenset((-z,a)),frozenset((-z,b)),frozenset((z,-a,-b))]
            self.records.append(row);return i
        if tag=='t':
            C=frozenset(row[1])
            if not any(-x in C for x in C):raise ValueError('taut')
        elif tag=='w':
            _,j,C=row;C=frozenset(C)
            if not(0<=j<i)or not self.db[j]<=C:raise ValueError('weak')
        elif tag=='s':
            _,j,k,p,C=row;C=frozenset(C)
            if not(0<=j<i and 0<=k<i):raise ValueError('ref')
            A,B=self.db[j],self.db[k]
            if not(p in A and -p in B and (A-{p})|(B-{-p})==C):raise ValueError('res')
        else:raise ValueError('tag')
        if any(not 0<abs(x)<=self.n for x in C):raise ValueError('range')
        self.db.append(C);self.records.append(row);return i
def pullback(source_raw,seed,target_raw,target_proof,base_map,initial_refs):
    try:
        P=State(source_raw);T=State(target_raw)
        sr,unused=decode(seed)
        for row in sr:P.emit(row)
        if not 0<=unused<len(P.db):raise ValueError('seed terminal')
        if len(base_map)!=T.n or any(not 0<abs(x)<=P.n for x in base_map):raise ValueError('map')
        if len(initial_refs)!=len(T.db):raise ValueError('refs')
        mp=[0]+list(base_map)
        def lit(x):return mp[x]if x>0 else -mp[-x]
        def clause(C):return frozenset(lit(x)for x in C)
        ind=list(initial_refs)
        for C,i in zip(T.db,ind):
            if not 0<=i<len(P.db)or P.db[i]!=clause(C):raise ValueError('seed initial')
        tr,term=decode(target_proof)
        collision=0
        for row in tr:
            q=T.emit(row);tag=row[0]
            if tag=='e':
                _,z,a,b=row
                z1=P.n+1;i=P.emit(('e',z1,lit(a),lit(b)));mp.append(z1)
                ind.extend((i,i+1,i+2))
                assert all(P.db[ind[h]]==clause(T.db[h])for h in (q,q+1,q+2))
                continue
            C=clause(T.db[q])
            if tag=='t':i=P.emit(('t',C))
            elif tag=='w':i=P.emit(('w',ind[row[1]],C))
            else:
                _,j,k,p,_=row;p=lit(p);A,B=P.db[ind[j]],P.db[ind[k]]
                V=(A-{p})|(B-{-p});assert V<=C
                i=P.emit(('s',ind[j],ind[k],p,V))
                if V!=C:i=P.emit(('w',i,C));collision+=1
            ind.append(i);assert P.db[i]==C
        if not 0<=term<len(T.db)or T.db[term]:raise ValueError('terminal')
        assert not P.db[ind[term]]
        out=encode_proof(P.records,ind[term]);assert check_er_native(source_raw,out)
        return out,collision,len(P.records)-len(sr)
    except (ValueError,IndexError,TypeError):return None
