"""Actual XOR span source/target, native ER row-combination lift, positive max-basis extraction."""
from pathlib import Path
from itertools import product,combinations
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3257_C3264/G3260'))
from lift3260 import *
from source3244 import g
def reduce(v,piv):
    while v:
        p=v.bit_length()-1
        if p not in piv:return v
        v^=piv[p]
    return 0
def base(cols,allowed):
    piv={};chosen=[]
    for j in sorted(allowed):
        v=reduce(cols[j],piv)
        if v:piv[v.bit_length()-1]=v;chosen.append(j)
    return piv,chosen
def augment_column(cols,chosen):
    piv,rr=base(cols,chosen);assert set(rr)==set(chosen)
    return next(j for j,c in enumerate(cols)if reduce(c,piv))
def sumcols(A,ss):
    r=0
    for i in ss:r^=A[i]
    return r
class SpanCNF:
    def __init__(self,cols,bs,b,d):
        self.cols=cols;self.bs=bs;self.b=b;self.d=d;self.m=len(cols)
        self.w=len(bs[0]);self.n=self.w*self.m;self.sel=[]
        core=[]
        for j,v in enumerate(bs):
            sh=j*self.w
            C=xor_gate(sh,sh+1,sh+self.w-1)+[((sh+i,x),)for i,x in enumerate(v)]
            self.n+=1;self.sel.append(self.n);s=self.n
            core += [(-s,)+tuple(row)for row in signed(C)]
        self.core=core
        self.n+=1;zero=self.n;G=[(-zero,)];self.gates=[]
        self.zero=zero;out=[]
        for i in range(d):
            p=zero
            for j,c in enumerate(cols):
                if c>>i&1:
                    self.n+=1;z=self.n
                    G+=xor_sgn(p,self.sel[j],z);self.gates.append((p,self.sel[j],z));p=z
            out.append(p)
        self.out=out;self.G=G;self.units=[(x if b>>i&1 else -x,)for i,x in enumerate(out)]
        self.src=core+G+self.units;self.sraw=raw(from_signed(self.src))
        # Genuine elementary invertible row update: last row ^= first row.
        self.oldn=self.n;self.n+=1;z=self.n
        self.ext=xor_sgn(out[-1],out[0],z)
        self.tunits=self.units[:-1]+[(z if (b>>(d-1)^b)&1 else -z,)]
        self.tgt=core+G+self.ext+self.tunits;self.traw=raw(from_signed(self.tgt))
    def eval(self,ss):
        a=[0]*(self.n+1)
        for j,v in enumerate(self.bs):a[1+j*self.w:1+(j+1)*self.w]=v
        for j,s in enumerate(self.sel):a[s]=int(j in ss)
        for x,y,z in self.gates:a[z]=a[x]^a[y]
        a[self.n]=a[self.out[-1]]^a[self.out[0]]
        return tuple(a[1:self.oldn+1]),tuple(a[1:])
    def cert(self):
        # Actual source Val + paid new gate definition => target Val.
        src=self.src+self.ext;bb=list(src);flags=[]
        for clause in self.tgt:
            k=self.n+len(flags)+1;flags.append(k)
            bb += [(-k,-l)for l in clause]+[(k,)+tuple(clause)]
        last=len(bb);bb.append(tuple(flags));p=Proof(bb,last)
        units=[p.rup((-f,))for f in flags];cur=last
        for f,u in zip(flags,units):
            if f in p.db[cur]:cur=p.res(cur,u,f)
        assert not p.db[cur]
        rr=tuple(N.encode_formula(from_signed(bb)))+(1,);pr=encode_proof(p.rec,cur)
        assert check_er_native(rr,pr) and not check_er_native(rr,pr[:-1])
        return len(p.rec),len(rr),len(pr)
cols=(1,2,3,1,4,4,5);ranks=0;tests=0
r=len(base(cols,range(len(cols)))[0]);assert r==3
for mask in product((0,1),repeat=len(cols)):
    pos={i for i,x in enumerate(mask)if x}
    piv,M=base(cols,pos)
    if len(M)<r:
        j=augment_column(cols,M);assert j not in pos
        assert len(base(cols,M+[j])[0])==len(M)+1
        tests+=1
    # All represented span membership checked against explicit subset sums.
    sums={sumcols(cols,ss)for c in range(len(M)+1)for ss in combinations(M,c)}
    for b in range(8):assert (reduce(b,piv)==0)==(b in sums);ranks+=1
imgs=tuple(g(s)for s in product((0,1),repeat=3))
outs=tuple(b for b in product((0,1),repeat=4)if b not in imgs)
E,ep=carrier((0,1),outs[0])
b=5;total=qc=prr=prb=rrb=0
for missing in ({4,5,6},{5,6}):
    bs=[];i=j=0
    for c in range(len(cols)):
        if c in missing:bs.append(outs[j]);j+=1
        else:bs.append(imgs[i]);i+=1
    pos=set(range(len(cols)))-missing;S=SpanCNF(cols,bs,b,3)
    piv,M=base(cols,pos);cnt=0
    for mask in product((0,1),repeat=len(cols)):
        ss={i for i,x in enumerate(mask)if x}
        a,v=S.eval(ss);want=ss<=pos and sumcols(cols,ss)==b
        assert bool(N.raw_verify(S.sraw,a))==bool(N.raw_verify(S.traw,v))==want;total+=1
        if len(ss)<=1 or ss=={0,4}:
            _,ok=real_reply(E,ep,3,S.traw,v);assert ok==want;qc+=1
        cnt+=want
    assert bool(cnt)==(reduce(b,piv)==0)
    q,r0,p=S.cert();prr+=q;rrb+=r0;prb+=p
    print('actual linear source/row-transformed raw bits',len(S.sraw),len(S.traw),
          'missing',len(missing),'rank deficit',r-len(M),'satisfying coefficients',cnt,flush=True)
print('full-column augmentation controls',tests,'span checks',ranks,'native Val',total,'Q',qc,
      'actual row lift ER records',prr,'miter bits',rrb,'proof bits',prb,flush=True)
