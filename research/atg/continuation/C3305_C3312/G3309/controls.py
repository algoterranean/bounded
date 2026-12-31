"""Actual guarded g-preimage split clauses, explicit native ER provenance,
and a final affine refutation; countercheck contextual clause extraction."""
from pathlib import Path
from itertools import product
import sys, json
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3257_C3264/G3260'))
from lift3260 import *
from source3244 import g

def rawc(C):return tuple(N.encode_formula(from_signed(C)))+(1,)
def verify(C,a):
    width=max((abs(i) for c in C for i in c),default=0)
    return bool(N.raw_verify(rawc(C)[:-1],tuple(a[:width])))
def proof_unsat(C):
    p=Proof(C,-1)
    cur=p.rup(())
    assert not p.db[cur]
    r=rawc(C);proof=encode_proof(p.rec,cur)
    assert check_er_native(r,proof) and not check_er_native(r,proof[:-1])
    return dict(records=len(p.rec),raw_bits=len(r),proof_bits=len(proof))
def sx(cols,ss):
    x=0
    for i in ss:x^=cols[i]
    return x
class SplitCNF:
    def __init__(self,cols,labels,b,r):
        self.cols=cols;self.labels=labels;self.b=b
        self.w=len(labels[0]);m=len(cols);self.n=self.w*m
        guard=[];self.sel=[]
        for j,v in enumerate(labels):
            sh=j*self.w
            C=xor_gate(sh,sh+1,sh+self.w-1)+[((sh+i,x),)for i,x in enumerate(v)]
            self.n+=1;self.sel.append(self.n);s=self.n
            guard += [(-s,)+tuple(row)for row in signed(C)]
        self.guard=guard;self.guard_n=self.n
        self.n+=1;zero=self.n;G=[(-zero,)];self.gates=[];out=[]
        self.zero=zero
        for i in range(r):
            p=zero
            for j,c in enumerate(cols):
                if c>>i&1:
                    self.n+=1;z=self.n
                    G+=xor_sgn(p,self.sel[j],z);self.gates.append((p,self.sel[j],z));p=z
            out.append(p)
        self.out=out;self.affine=G+[(p if b>>i&1 else -p,)for i,p in enumerate(out)]
        self.source=self.guard+self.affine
    def eval(self,ss):
        a=[0]*(self.n+1)
        for j,v in enumerate(self.labels):a[1+j*self.w:1+(j+1)*self.w]=v
        for j,s in enumerate(self.sel):a[s]=int(j in ss)
        for x,y,z in self.gates:a[z]=a[x]^a[y]
        return a[1:]
    def cut_proof(self,clause,context=False):
        C=(self.source if context else self.guard)+[(-l,)for l in clause]
        return proof_unsat(C)
    def violated(self,c,a):
        return all(a[abs(l)-1]!=(l>0) for l in c)

def remap_rec(rec,m):
    if rec[0]=='s':
        _,i,j,p,C=rec
        return ['s',m[i],m[j],p,C]
    if rec[0]=='w':
        _,i,C=rec
        return ['w',m[i],C]
    raise AssertionError(rec)
def deps(rec):
    return rec[1:3] if rec[0]=='s' else rec[1:2]
def conclusion(rec):
    return tuple(rec[4] if rec[0]=='s' else rec[2])
def reachable(src,records,root):
    todo=[root];seen=set()
    while todo:
        x=todo.pop()
        if x in seen:continue
        seen.add(x)
        if x>=len(src):todo.extend(deps(records[x-len(src)]))
    return seen
def split_slice(S,records,root):
    # Automatic provenance from full proof DAG, not asserted by a prover.
    src=S.source;n0=len(src);pure=[i<len(S.guard) for i in range(n0)]
    db=list(map(tuple,src))
    for rec in records:
        pure.append(all(pure[i]for i in deps(rec)));db.append(conclusion(rec))
    R=reachable(src,records,root)
    cuts=sorted({i for x in R if x>=n0 and not pure[x] for i in deps(records[x-n0]) if pure[i]})
    assert not pure[root] and cuts
    assert all(all(abs(l) in S.sel for l in db[x]) for x in cuts)
    guard_miters=[]
    for x in cuts:
        # Use actual guard ancestors, add falsifying units, finish by
        # literal resolution with those units; do not regenerate a proof.
        c=db[x];gsrc=S.guard+[(-l,)for l in c]
        M={i:i for i in range(len(S.guard))};rr=[]
        for i in sorted(reachable(src,records,x)):
            assert pure[i]
            if i>=n0:
                M[i]=len(gsrc)+len(rr);rr.append(remap_rec(records[i-n0],M))
        cur=M[x];remaining=set(c)
        for k,l in enumerate(c):
            remaining.remove(l);j=len(gsrc)+len(rr)
            rr.append(['s',cur,len(S.guard)+k,l,sorted(remaining)]);cur=j
        r=rawc(gsrc);p=encode_proof(rr,cur)
        assert check_er_native(r,p) and not check_er_native(r,p[:-1])
        guard_miters.append(dict(records=len(rr),raw_bits=len(r),proof_bits=len(p)))
    fsrc=S.affine+[db[x] for x in cuts]
    M={i:i-len(S.guard) for i in range(len(S.guard),n0)}
    M.update({x:len(S.affine)+j for j,x in enumerate(cuts)})
    rr=[]
    for i in sorted(R):
        if i>=n0 and not pure[i]:
            M[i]=len(fsrc)+len(rr);rr.append(remap_rec(records[i-n0],M))
    r=rawc(fsrc);p=encode_proof(rr,M[root])
    assert check_er_native(r,p) and not check_er_native(r,p[:-1])
    return dict(boundary=cuts,guard_miters=guard_miters,
                final_slice=dict(records=len(rr),raw_bits=len(r),proof_bits=len(p)))

def full_split_proof(S,cuts):
    # First derive actual cut clauses from guard input clauses only.
    G=Proof(S.guard,-1);cutids=[G.rup(c) for c in cuts]
    # Final proof may see only affine input clauses and projected cuts.
    H=Proof(S.affine+cuts,-1);end=H.rup(())
    src=S.source;records=[];gm={i:i for i in range(len(S.guard))}
    for j,rec in enumerate(G.rec):
        original=len(S.guard)+j
        gm[original]=len(src)+len(records)
        records.append(remap_rec(rec,gm))
    hm={i:len(S.guard)+i for i in range(len(S.affine))}
    for i,k in enumerate(cutids):hm[len(S.affine)+i]=gm[k]
    for j,rec in enumerate(H.rec):
        original=len(S.affine)+len(cuts)+j
        hm[original]=len(src)+len(records)
        records.append(remap_rec(rec,hm))
    r=rawc(src);p=encode_proof(records,hm[end])
    assert check_er_native(r,p) and not check_er_native(r,p[:-1])
    return dict(guard_rows=len(G.rec),affine_rows=len(H.rec),records=len(records),raw_bits=len(r),proof_bits=len(p),
                cutids=[gm[k] for k in cutids], extracted=split_slice(S,records,hm[end]))

imgs=tuple(g(s)for s in product((0,1),repeat=3))
outs=tuple(b for b in product((0,1),repeat=4)if b not in imgs)
# Full rank5: four independent absent directions counted three missing rank.
# Target b=4 is representable by one absent column.  Two columns in
# that direction are absent.  Guard-only proof of cut C1 has a positive
# alpha literal; C2 is negative unit. Final affine proof combines them.
cols=(1,2,4,4,8,16)
labels=(imgs[0],imgs[1],outs[0],outs[1],outs[2],outs[3]);missing={2,3,4,5}
S=SplitCNF(cols,labels,4,5)
C1=(-S.sel[2],S.sel[0]);C2=(-S.sel[3],);cuts=[C1,C2]
proofs=[S.cut_proof(c)for c in cuts]
final=proof_unsat(S.affine+cuts)
full=full_split_proof(S,cuts)
vals=0;cutchecks=0;affinechecks=0
for mask in product((0,1),repeat=len(cols)):
    ss={j for j,x in enumerate(mask)if x};a=S.eval(ss)
    goodguard=not bool(ss&missing)
    affine=(sx(cols,ss)==S.b)
    assert verify(S.guard,a)==goodguard;vals+=1
    assert verify(S.affine,a)==affine;vals+=1
    assert verify(S.source,a)==(goodguard and affine);vals+=1
    for c in cuts:
        assert not goodguard or not S.violated(c,a);cutchecks+=1
    if affine:
        assert any(S.violated(c,a)for c in cuts)
        affinechecks+=1
        for c in cuts:
            if S.violated(c,a): assert {-l for l in c if l<0} <= {S.sel[i] for i in ss}
# Sparse target solution of weight1; at least one violated guard lemma 
# has its negative support in that actual singleton selector.
a=S.eval({2});assert verify(S.affine,a) and S.violated(C1,a)
assert not verify(S.guard,a)
# Actual contextual false-absence counterexample on satisfiable source.
T=SplitCNF((1,2,4),imgs[:3],1,3)
fake=(-T.sel[1],)
fp=T.cut_proof(fake,context=True)
a=T.eval({1});assert verify(T.guard,a) and T.violated(fake,a)
assert T.labels[1] in imgs
b=T.eval({0});assert verify(T.source,b)
print('split proof actual guard raw bits',len(rawc(S.guard)),'affine bits',len(rawc(S.affine)),'full source bits',len(rawc(S.source)))
print('guard-only miter proof data',json.dumps(proofs),'final split affine refutation',json.dumps(final))
print('merged actual native ER DAG split provenance',json.dumps(full))
print('full rank 5 positive rank 2, rank deficiency 3; target one-column sparse solution; extracted clause negative support 1')
print('actual native Val comparisons',vals,'guard consequence masks',cutchecks,'affine solution masks',affinechecks)
print('context-dependent fake absent label: genuine positive preimage, guard-only satisfying counterexample, full source SAT, contextual native ER proof accepted',json.dumps(fp))
print('all original, merged, extracted split and contextual proofs reject truncation')
