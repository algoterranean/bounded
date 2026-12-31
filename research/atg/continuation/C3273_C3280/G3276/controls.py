"""Threshold local menu: actual native CNF, marked ER lift and Q replay."""
from pathlib import Path
from itertools import product,combinations
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3257_C3264/G3260'))
from lift3260 import *
from source3244 import product_formula,g

def distinct(xs):return list(dict.fromkeys(xs))
class Threshold:
    def __init__(self,bs,t):
        self.bs=distinct(bs);self.t=t;self.m=len(self.bs);self.w=len(bs[0])
        assert len(self.bs)==len(bs) and 1<=t<=self.m
        self.core=product_formula(bs)
        self.n=self.m*self.w
        self.sel=list(range(self.n+1,self.n+self.m+1));self.n+=self.m
        G=[];self.gates=[]
        def fresh():
            self.n+=1;return self.n
        def unit(v):
            z=fresh();G.append((z if v else -z,));self.gates.append((z,(),int(v)));return z
        def op(x,y,is_and):
            z=fresh()
            if is_and:G.extend(and_gate(x,y,z))
            else:G.extend([(z,-x),(z,-y),(-z,x,y)])
            self.gates.append((z,(x,y),is_and));return z
        one=unit(1);zero=unit(0)
        dp=[one]+[zero]*t
        for s in self.sel:
            dp=[one]+[op(dp[k],op(s,dp[k-1],True),False)for k in range(1,t+1)]
        self.go=dp[t];self.G=G
        self.rows=[];self.cores=[]
        for j,b in enumerate(bs):
            sh=j*self.w
            c=xor_gate(sh,sh+1,sh+self.w-1)+[((sh+i,v),) for i,v in enumerate(b)]
            cc=signed(c);self.cores.append(cc)
            self.rows += [(-self.sel[j],)+tuple(row)for row in cc]
        self.rows+=G+[(self.go,)]
        self.raw=raw(from_signed(self.rows))
    def assign(self,ss,data=None):
        # literal source core gate assignment per selected row; arbitrary absent fallback.
        data=data or self.bs
        a=[0]*(self.n+1)
        for j,v in enumerate(data):a[1+j*self.w:1+(j+1)*self.w]=v
        for j,z in enumerate(self.sel):a[z]=int(j in ss)
        for z,xy,q in self.gates:
            if not xy:a[z]=q
            else:
                x,y=xy;a[z]=a[x]&a[y] if q else a[x]|a[y]
        return tuple(a[1:])
    def cert(self,ss):
        # actual implication: selected source preimage clauses + fixed witness
        # selector bits + counter gate definitions => every actual target clause.
        assert len(ss)>=self.t
        src=[row for j in ss for row in self.cores[j]]
        src+=[(z if j in ss else -z,)for j,z in enumerate(self.sel)]+self.G
        bb=list(src);flags=[]
        for clause in self.rows:
            k=self.n+len(flags)+1;flags.append(k)
            bb += [(-k,-l) for l in clause]+[(k,)+tuple(clause)]
        last=len(bb);bb.append(tuple(flags));P0=Proof(bb,last)
        units=[P0.rup((-f,))for f in flags];cur=last
        for f,u in zip(flags,units):
            if f in P0.db[cur]:cur=P0.res(cur,u,f)
        assert not P0.db[cur]
        rr=tuple(N.encode_formula(from_signed(bb)))+(1,)
        pr=encode_proof(P0.rec,cur)
        assert check_er_native(rr,pr)
        assert not check_er_native(rr,pr[:-1])
        return len(P0.rec),len(pr),len(rr)
seeds=tuple(product((0,1),repeat=3));imgs=tuple(g(s)for s in seeds)
outs=tuple(b for b in product((0,1),repeat=4) if b not in imgs)
E,ep=carrier((0,1),outs[0]);prefix=[]
# Actual canonical passing prefix before selecting the menu.
B=Threshold(imgs[:3],2)
a=B.assign((0,1));z,ok=real_reply(E,ep,3,B.raw,a);assert ok
prefix.append(z)
j=(sum(map(len,prefix))+sum(O.unmark(O.fields(z)[4])))%8
def seq(L,n):return tuple(L[(j+i)%len(L)]for i in range(n))
# Same threshold t=4 and local guaranteed lower missing bound ℓ=3.
# Positive control missing2; blocked controls missing3 (slack0), missing4(slack1).
vals=qs=passers=0;proof_rows=proof_bits=raw_bits=0
for m_bad in (2,3,4):
    bs=seq(imgs,6-m_bad)+seq(outs,m_bad)
    T=Threshold(bs,4)
    pos=tuple(range(6-m_bad));ell=len(bs)-T.t+1
    miss=m_bad;assert ell==3
    for k in range(7):
        for ss in combinations(range(6),k):
            a=T.assign(ss)
            got=N.raw_verify(T.raw,a)
            want=len(ss)>=T.t and all(i in pos for i in ss)
            assert got==want;vals+=1
            if k==4:
                _,ok=real_reply(E,ep,3,T.raw,a);assert ok==want
                qs+=1;passers+=ok
    if m_bad==2:
        m,p,r=T.cert(pos);proof_rows+=m;proof_bits+=p;raw_bits+=r
    # Guess preimages of all but ℓ+d distinct core values using exact d.
    if miss>=ell:
        d=miss-ell;guesses=0
        for U in combinations(range(6),ell+d):
            if all(i in pos for i in range(6) if i not in U):
                assert set(U)==set(range(6-m_bad,6));guesses+=1
        assert guesses==1
    print('threshold raw',len(T.raw),'missing',m_bad,'lower',ell,'slack',miss-ell,flush=True)
print('native threshold Val',vals,'actual Q',qs+1,'passing terminal',passers,'actual ER records',proof_rows,'proof bits',proof_bits,'miter bits',raw_bits,flush=True)
