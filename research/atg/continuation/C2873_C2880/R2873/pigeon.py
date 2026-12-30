"""Literal R2865 U_K projection to functional PHP; checked proof substitution.
Then actual ordinary reached first-repeat packets on one-hot witness family."""
from pathlib import Path
from itertools import product,combinations
import sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2865_C2872'/'R2865'))
sys.path.insert(0,str(root/'C2001_C2008'/'G2004'))
import menu as M   # includes prior dependency fixture checks, counted separately
import packed_q as Q
N=Q.N
cl=M.cl;pos=M.pos;neg=M.neg;res=M.res
def onehot(k):
    return [cl(pos(l) for l in range(k))]+[cl([neg(i),neg(j)]) for i,j in combinations(range(k),2)]
def fphp(k):
    return [cl((i*k+v,b) for v,b in c) for i in range(k+1) for c in onehot(k)]+[
        cl([neg(i*k+l),neg(j*k+l)]) for i,j in combinations(range(k+1),2) for l in range(k)]
def project_proof(H,P,k,slots):
    q=(k+1)*k
    maps={s:(i*k+l if b else None) for (i,j,l,b),s in slots.items()}
    def var(v):return maps[v] if v>=q else v
    def trans(c):
        out=set()
        for v,b in c:
            x=var(v)
            if x is None:
                if not b:return None # selector false variable, negative literal true
                continue
            if (x,not b) in out:return None
            out.add((x,b))
        return cl(out)
    F=fphp(k);fmap={c:i for i,c in enumerate(F)}
    assert {trans(c) for c in H if trans(c) is not None}==set(F)
    C=M.verify(H,P);new=[];mp={}
    def emit(row):new.append(row);return len(new)-1
    for t,p in enumerate(P):
        c=trans(C[t])
        if c is None:continue
        if p[0]=='ax':out=emit(('ax',fmap[c],c))
        else:
            _,i,j,v,_=p;vv=var(v)
            if vv is None or trans(C[i]) is None or trans(C[j]) is None:
                if vv is None:
                    # pivot maps false: positive-pivot parent remains unsatisfied.
                    out=mp[i]
                else:
                    assert not (trans(C[i]) is None and trans(C[j]) is None)
                    out=mp[j] if trans(C[i]) is None else mp[i]
            else:
                a,b=mp[i],mp[j];ac,bc=new[a][-1],new[b][-1]
                if pos(vv) not in ac:out=a
                elif neg(vv) not in bc:out=b
                else:out=emit(('r',a,b,vv,res(ac,bc,vv)))
        assert new[out][-1]<=c
        mp[t]=out
    assert new[mp[len(P)-1]][-1]==cl([])
    new=new[:mp[len(P)-1]+1];M.verify(F,new)
    return new
nchecks=0;rawbits=0;prooflines=0;projectedlines=0
for k in (1,2,3):
    A=onehot(k);H,slots=M.make_U(A,k,list(range(k)),k)
    P=M.dp_refute(H,list(slots.values())+list(range((k+1)*k)))
    P2=project_proof(H,P,k,slots)
    assert len(P2)<=len(P)
    U=N.encode_formula([sorted(c) for c in H]);PH=N.encode_formula([sorted(c) for c in fphp(k)])
    assert not N.raw_verify(U,[0]*((k+1)*k+len(slots)))
    assert not N.raw_verify(PH,[0]*((k+1)*k))
    nchecks+=2;rawbits+=len(U)+len(PH);prooflines+=len(P);projectedlines+=len(P2)
    print('PHP fixture K',k,'U/FPHP raw bits',len(U),len(PH),'original/projected lines',len(P),len(P2))

# Actual reached source fragment: code reads first differing raw bit of F and G.
def distinguish(F,G):
    first=next(i for i in range(min(len(F),len(G))+1)
               if N.read_input(F,i+1)!=N.read_input(G,i+1))
    q=first+2;target=N.read_input(G,first+1)
    rows=[]
    for s in range(q):
        for a in range(4):
            for _ in product(range(3),repeat=5):
                dest=s+1 if s<q-1 else (q if a==target else q+1)
                rows.append(N.Row(dest,(0,0,0,0,0,2 if s<q-1 else 1,1,1,1,1,1)))
    return N.serialize(rows,q,5)
def run(E,F):
    q,rows=N.parse(E,5);machine=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    hist=[Q.snap(machine)]
    while machine.s<q:
        machine.step();hist.append(Q.snap(machine))
    return hist,(q,rows)
def pkt_checks(F,G,k):
    E=distinguish(F,G);HF,parsed=run(E,F);HG,_=run(E,G)
    empty=[0]*k;u=Q.mark([1,1]);rF=Q.build(E,F,HF,2)
    assert not rF.yes
    assert Q.check_q(E,Q.mark(F),u,Q.mark(empty),rF,parsed)
    count=0
    for a in product((False,True),repeat=k):
        isone=sum(a)==1
        assert N.raw_verify(F,a)==N.raw_verify(G,a)==isone
        rG=Q.build(E,G,HG,2,a)
        assert rG.yes
        assert Q.check_q(E,Q.mark(G),u,Q.mark(empty),rG,parsed)==isone
        # genuine repeated raw key F: same NO packet invalid iff a satisfies F.
        assert Q.check_q(E,Q.mark(F),u,Q.mark(a),rF,parsed)==(not isone)
        count+=2
    print('real first-repeat K',k,'native E/F/G bits',len(E),len(F),len(G),
          'F/G elapsed',rF.t,len(HG)-1,'Q controls',count+1)
    return count+1
phys=0
for k in (2,3):
    A=onehot(k);F=N.encode_formula([sorted(c) for c in A])
    G=N.encode_formula([sorted(c) for c in A]+[[(0,True),(0,False)]])
    assert F!=G;phys+=pkt_checks(F,G,k)
print('new literal raw checks',nchecks,'U/FPHP raw bits',rawbits,'original/projected proof lines',prooflines,projectedlines,'real Q checks',phys)
