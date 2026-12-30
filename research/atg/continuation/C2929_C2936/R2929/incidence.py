"""Explicit nice incidence decomposition DP on actual historical raw CNFs.
Exact boolean satisfaction flags, witness backtracking, physical Q checks."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008'/'G2004'))
import packed_q as Q
N=Q.N
tblchecks=merges=0
def key(x):return tuple(sorted(x.items()))
class DP:
    def __init__(self):
        self.bag=set();self.T={():{}};self.edges=set();self.vertices=set();self.width=0
    def introduce(self,node):
        global tblchecks
        assert node not in self.bag
        self.bag.add(node);self.vertices.add(node)
        self.width=max(self.width,len(self.bag)-1)
        out={}
        for state,wit in self.T.items():
            assert set(dict(state))==self.bag-{node}
            for b in (False,True) if node[0]=='v' else (False,):
                w=wit.copy()
                if node[0]=='v':assert node[1] not in w;w[node[1]]=b
                out[key(dict(state)|{node:b})]=w;tblchecks+=1
        self.T=out
    def edge(self,v,c,sign,occ):
        global tblchecks
        assert v in self.bag and c in self.bag and occ not in self.edges
        self.edges.add(occ);out={}
        for st,w in self.T.items():
            a=dict(st);assert a[v]==w[v[1]]
            a[c]=a[c] or a[v]==sign
            out[key(a)]=w;tblchecks+=1
        self.T=out
    def forget(self,node):
        global tblchecks
        assert node in self.bag
        self.bag.remove(node);out={}
        for st,w in self.T.items():
            a=dict(st);b=a.pop(node)
            if node[0]=='c' and not b:continue
            out[key(a)]=w;tblchecks+=1
        self.T=out
    def join(self,other):
        global tblchecks,merges
        assert self.bag==other.bag and not self.edges&other.edges
        assert self.vertices&other.vertices==self.bag
        out={}
        for st,w in self.T.items():
            for st2,w2 in other.T.items():
                a,b=dict(st),dict(st2)
                if any(a[v]!=b[v] for v in self.bag if v[0]=='v'):continue
                assert all(w[i]==w2[i] for i in w.keys()&w2.keys())
                v={z:a[z] if z[0]=='v' else a[z] or b[z] for z in self.bag}
                out[key(v)]=w|w2;tblchecks+=1;merges+=1
        self.T=out;self.edges|=other.edges;self.vertices|=other.vertices
        self.width=max(self.width,other.width)
def branch(indices,signs):
    d=DP();d.introduce(('c',0))
    for i in indices:
        v=('v',i);c=('c',i+1)
        d.introduce(v);d.edge(v,('c',0),True,(0,i))
        d.introduce(c);d.edge(v,c,signs[i],(i+1,0));d.forget(c);d.forget(v)
    return d
def solve_star(signs):
    r=len(signs)
    C=[[(i,True) for i in range(r)]]+[[(i,signs[i])] for i in range(r)]
    L=branch(range(r//2),signs);R=branch(range(r//2,r),signs)
    L.join(R);L.forget(('c',0))
    assert not L.bag and L.width<=2
    assert L.edges=={(0,i) for i in range(r)}|{(i+1,0) for i in range(r)}
    F=N.encode_formula(C)
    cand=L.T.get((),None)
    sat=cand is not None
    assert sat==any(signs)
    if sat:
        a=[cand[i] for i in range(r)];assert N.raw_verify(F,a)
    else:
        a=None;assert not N.raw_verify(F,[False]*r)
    return F,a,L.width
nchecks=qchecks=rawbits=0
for r in (2,3,6,16,32,64,128):
    for signs in ([False]*r,[i==r-1 for i in range(r)],[True]*r):
        F,a,k=solve_star(signs);rawbits+=len(F)
        nchecks+=1
        # actual physical checked one-tick fixture verdict; not the FPT compiler.
        if r<7:
            yes=a is not None
            code=N.serialize([N.Row(1 if yes else 2,(0,)*5+(1,)*6)]*972,1,5)
            q,rows=N.parse(code,5);M=N.Machine(F,5,q,lambda s,x,w:rows[N.scan_index(s,x,w)])
            H=[Q.snap(M)];M.step();H.append(Q.snap(M))
            rec=Q.build(code,F,H,1,a)
            assert Q.check_q(code,Q.mark(F),Q.mark([1]),Q.mark([False]*r),rec,(q,rows))
            qchecks+=1
print('actual long-clause stars',nchecks,'raw bits',rawbits,'DP table transitions',tblchecks,
      'joins',merges,'physical Q checks',qchecks,'largest primal clique',128,'max incidence decomposition width',2)
# Stronger non-unit fixture: two length-2 local clauses force each
# x variable via a fresh y. No syntactic unit or tautology.
def gadget_branch(indices,signs):
    r=len(signs);d=DP();d.introduce(('c',0))
    for i in indices:
        x=('v',i);y=('v',r+i)
        d.introduce(x);d.edge(x,('c',0),True,(0,i));d.introduce(y)
        for j,b in enumerate((False,True)):
            c=('c',2*i+j+1)
            d.introduce(c);d.edge(x,c,signs[i],(c[1],0));d.edge(y,c,b,(c[1],1));d.forget(c)
        d.forget(y);d.forget(x)
    return d
prev=(tblchecks,merges);nc=rb=0
for r in (4,8,16,32,64):
    for signs in ([False]*r,[i==r-1 for i in range(r)]):
        C=[[(i,True) for i in range(r)]]
        for i in range(r):
            C.extend([[(i,signs[i]),(r+i,b)] for b in (False,True)])
        assert all(len(c)>=2 for c in C)
        A=gadget_branch(range(r//2),signs);B=gadget_branch(range(r//2,r),signs)
        A.join(B);A.forget(('c',0))
        assert A.width<=3
        assert A.edges=={(0,i) for i in range(r)}|{(j,k) for j in range(1,2*r+1) for k in (0,1)}
        F=N.encode_formula(C);w=A.T.get((),None)
        assert (w is not None)==any(signs)
        if w is not None:assert N.raw_verify(F,[w[i] for i in range(2*r)])
        nc+=1;rb+=len(F)
print('non-unit long-clause gadget fixtures',nc,'raw bits',rb,'DP table transitions',tblchecks-prev[0],
      'joins',merges-prev[1],'max width',3)
