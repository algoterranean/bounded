"""Actual signed native ER, local bounded-arity algebraic normalization."""
from pathlib import Path
import sys,itertools
D=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(D/'C3273_C3280/A3278'))
from seed import State,rup,raw,encode_proof,check_er_native,pullback,parse_raw,Reduction,N

class Macro:
    def __init__(self,P):
        self.P=P; self.cache={}; self.defs={}; self.proven={}; self.products={};self.normalized={};self.congs={}
        self.zero=self.AND(1,-1)
        i,j,k=self.defs[self.zero]
        self.zz=P.emit(('s',i,j,1,{-self.zero}))
        self.one=-self.zero
    def AND(self,a,b):
        key=('a',a,b)
        if key not in self.cache:
            z=self.P.n+1;i=self.P.emit(('e',z,a,b))
            self.defs[z]=tuple(range(i,i+3)); self.cache[key]=z
        return self.cache[key]
    def XOR(self,a,b):
        key=('x',a,b)
        if key not in self.cache:
            p=self.AND(a,-b);q=self.AND(-a,b);t=self.AND(-p,-q)
            w=-t;self.defs[w]=self.defs[p]+self.defs[q]+self.defs[t]
            self.cache[key]=w
        return self.cache[key]
    def prove(self,C,refs,split):
        """Prove one actual clause by explicit bounded local case splitting."""
        C=frozenset(C); refs=list(dict.fromkeys(refs))
        key=(C,tuple(refs),tuple(split))
        if key in self.proven:return self.proven[key]
        if any(-x in C for x in C):return self.P.emit(('t',C))
        ss=sorted({abs(x)for x in split}-{abs(x)for x in C})
        assert len(ss)<=5, ss
        def go(i,B):
            if i==len(ss):return rup(self.P,B,refs)
            v=ss[i];l=go(i+1,B|{v});r=go(i+1,B|{-v})
            return self.P.emit(('s',l,r,v,B))
        out=go(0,C);self.proven[key]=out;return out
    def eq(self,a,b,refs,split=()):
        return [self.prove([-a,b],refs,split),self.prove([a,-b],refs,split)]
    def trans(self,a,b,c,ab,bc):
        return self.eq(a,c,ab+bc,[b])
    def chain(self,L):
        acc=[self.zero]
        for x in L:acc.append(self.XOR(acc[-1],x))
        return acc
    def rewrite(self,L,start,kind):
        """One adjacent transposition/cancellation, all suffix gates retained."""
        A=self.chain(L);p,x,y=A[start],L[start],L[start+1]
        if kind=='swap':
            M=L[:start]+[y,x]+L[start+2:];B=self.chain(M)
            er=self.eq(A[start+2],B[start+2],self.defs[A[start+1]]+self.defs[A[start+2]]+self.defs[B[start+1]]+self.defs[B[start+2]], [p,x,y])
            ia=ib=start+2
        else:
            assert x==y
            M=L[:start]+L[start+2:];B=self.chain(M)
            er=self.eq(A[start+2],B[start],self.defs[A[start+1]]+self.defs[A[start+2]], [p,x])
            ia,ib=start+2,start
        for t in L[ia:]:
            e1,e2=A[ia+1],B[ib+1]
            er=self.eq(e1,e2,er+list(self.defs[e1])+list(self.defs[e2]),[A[ia],B[ib],t]);ia+=1;ib+=1
        return M,B[-1],er
    def normalize(self,L):
        L=list(L);a=self.chain(L)[-1];orig=a;er=self.eq(a,a,[])
        for i in range(len(L)):
            j=i
            while j and L[j]<L[j-1]:
                M,b,bc=self.rewrite(L,j-1,'swap'); er=self.trans(orig,a,b,er,bc);L,a=M,b;j-=1
        i=0
        while i+1<len(L):
            if L[i]==L[i+1]:
                M,b,bc=self.rewrite(L,i,'cancel');er=self.trans(orig,a,b,er,bc);L,a=M,b
            else:i+=1
        return L,a,er
    def product(self,t):
        """Canonical Boolean monomial on <=3 signed inputs; exact proof from
        actual left-associated raw product (constant simplification optional)."""
        assert len(t)==3
        if tuple(t) in self.products:return self.products[tuple(t)]
        a,b,c=t;u=self.AND(a,b);v=self.AND(u,c)
        ids=sorted(set(t)-{self.one})
        if self.zero in ids or any(-x in ids for x in ids):z=self.zero;defs=[]
        elif not ids:z=self.one;defs=[]
        elif len(ids)==1:z=ids[0];defs=[]
        else:
            z=self.AND(ids[0],ids[1]);defs=list(self.defs[z])
            if len(ids)==3:z=self.AND(z,ids[2]);defs+=list(self.defs[z])
        er=self.eq(v,z,list(self.defs[u])+list(self.defs[v])+defs+[self.zz],t)
        self.products[tuple(t)]=(v,z,er)
        return v,z,er
    def congruence(self,left,right,eqs):
        assert len(left)==len(right)==len(eqs)
        key=(tuple(left),tuple(right),tuple(tuple(e)for e in eqs))
        if key in self.congs:return self.congs[key]
        L,R=self.chain(left),self.chain(right); er=self.eq(L[0],R[0],[])
        for i,(x,y,xy)in enumerate(zip(left,right,eqs)):
            er=self.eq(L[i+1],R[i+1],er+xy+list(self.defs[L[i+1]])+list(self.defs[R[i+1]]),[L[i],R[i],x,y])
        self.congs[key]=(L[-1],R[-1],er)
        return L[-1],R[-1],er
    def delete_zero(self,L,i):
        A=self.chain(L);M=L[:i]+L[i+1:];B=self.chain(M)
        assert L[i]==self.zero
        er=self.eq(A[i+1],B[i],list(self.defs[A[i+1]])+[self.zz],[A[i]])
        for j,t in enumerate(L[i+1:]):
            e1,e2=A[i+j+2],B[i+j+1]
            er=self.eq(e1,e2,er+list(self.defs[e1])+list(self.defs[e2]),[A[i+j+1],B[i+j],t])
        return M,B[-1],er
    def normalize0(self,L):
        key=tuple(L)
        if key in self.normalized:return self.normalized[key]
        L=list(L);orig=a=self.chain(L)[-1];er=self.eq(a,a,[])
        while self.zero in L:
            i=L.index(self.zero);M,b,bc=self.delete_zero(L,i);er=self.trans(orig,a,b,er,bc);L,a=M,b
        N,c,bc=self.normalize(L)
        self.normalized[key]=(N,c,self.trans(orig,a,c,er,bc))
        return self.normalized[key]

def build_seed(t,d,k,source,base,cert):
    """Actual D3218 rank-k binary gate CNF; cert callback must return genuine
    source DB occurrence of required signed NORMALIZED output literal."""
    R=Reduction(t,d,k,0b11); target=tuple(R.raw)+(1,);P=State(source);M=Macro(P)
    mp=list(base(M) if callable(base) else base);assert R.C.nb==len(mp) and all(0<abs(x)<=P.n for x in mp)
    gm={}
    for op,w,a,b in R.C.gates:
        assert w==len(mp)
        z=(M.one if a else M.zero) if op=='c' else M.AND(mp[a],mp[b]) if op=='a' else M.XOR(mp[a],mp[b])
        mp.append(z);gm[w]=(op,a,b)
    # Actual rank verifier output factor products, matching literal gate order.
    a,b,c=d;stride=a+b+c;idx=2;output_refs={};stats=[0,0,0]
    for i,j,h in itertools.product(range(a),range(b),range(c)):
        L=[];W=[];eqs=[]
        for l in range(k):
            p,q,r=map(lambda u:mp[l*stride+u],(i,a+j,a+b+h))
            g1,g2=R.C.gates[idx:idx+2];idx+=2
            assert g1==('a',g1[1],l*stride+i,l*stride+a+j)
            assert g2==('a',g2[1],g1[1],l*stride+a+b+h)
            x,y,e=M.product((p,q,r));assert x==mp[g2[1]]
            L.append(x);W.append(y);eqs.append(e)
        if k==0:raise ValueError('use A3270 rank zero template')
        target_out=L[0];acc=M.chain(L)
        er=M.eq(target_out,acc[1],list(M.defs[acc[1]])+[M.zz],[target_out])
        for l in range(1,k):
            gate=R.C.gates[idx];idx+=1;old=target_out;target_out=mp[gate[1]]
            assert gate[0]=='x' and target_out==M.XOR(old,L[l])
            er=M.eq(target_out,acc[l+1],er+list(M.defs[target_out])+list(M.defs[acc[l+1]]),[old,acc[l],L[l]])
        cell=(i*b+j)*c+h
        assert target_out==mp[R.outputs[cell][0]]
        x,y,eq=M.congruence(L,W,eqs);assert x==acc[-1]
        er=M.trans(target_out,x,y,er,eq)
        norm,z,bc=M.normalize0(W)
        er=M.trans(target_out,y,z,er,bc)
        bit=t[cell];want=z if bit else -z
        ref=cert(M,cell,norm,z,bit)
        assert P.db[ref]==frozenset({want}), (cell,norm,want)
        unit=target_out if bit else -target_out
        output_refs[R.outputs[cell][0]]=rup(P,{unit},er+[ref])
        stats[0]+=len(L);stats[1]+=len(norm);stats[2]+=1
    assert idx==len(R.C.gates)
    refs=[]
    # Assemble all exact original target occurrences, with coordinate units
    # distinguished from initial constant units by their unique output gate ids.
    for C in R.C.clauses:
        mapped=frozenset(mp[i]if s else -mp[i]for i,s in C)
        if len(C)==1:
            w,s=C[0]
            if w in output_refs:ref=output_refs[w]
            else:assert mapped=={-M.zero};ref=M.zz
        elif any(-x in mapped for x in mapped):ref=P.emit(('t',mapped))
        else:
            # Gate output maximal original identifier; actual width tautologies above.
            w=max(i for i,s in C);op,a,b=gm[w]
            assert op in ('a','x')
            ref=M.prove(mapped,M.defs[mp[w]],[mp[a],mp[b]])
        assert P.db[ref]==mapped
        refs.append(ref)
    assert all(P.db[i]==frozenset(mp[abs(l)-1]if l>0 else -mp[-l-1]for l in A)for A,i in zip(parse_raw(target),refs))
    seed=encode_proof(P.records,refs[0])
    return seed,target,mp,refs,P,stats
