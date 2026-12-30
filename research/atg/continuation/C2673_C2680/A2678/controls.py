"""Actual proof-generated DP reduct source; shorter witnesses back-substitute.
Easy finite anchors only; no empirical hard-anchor assertion."""
from pathlib import Path
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/'C2009_C2016/G2012'));import outer as Q
sys.path.insert(0,str(C/'C2537_C2544/R2537'))
from native_prefix import parse_raw,check_er_native,encode_proof
s=(C/'C2641_C2648/A2646/cover_receipts.py').read_text();exec(s[s.index('class RUP:'):s.index('def producer(')])

def raw(F):return bytes(Q.mark(Q.N.encode_formula([[(abs(x)-1,int(x>0)) for x in c] for c in F])))
def width(F):return max([abs(x) for c in F for x in c]+[0])
def sat(F,w):return Q.val(raw(F),Q.mark(w))
def cltrue(C,w):return any(w[abs(x)-1]==(x>0) for x in C)
def shift(C,t):return [(abs(x)+t)*(1 if x>0 else -1) for x in C]
def down(x,k):
    assert abs(x)!=k;return (abs(x)-int(abs(x)>k))*(1 if x>0 else -1)
def parts(F,k):
    pos=[];neg=[];neutral=[]
    for c in F:
        if k in c and -k in c:continue # tautology removed
        if k in c:pos.append([x for x in c if x!=k])
        elif -k in c:neg.append([x for x in c if x!=-k])
        else:neutral.append(c)
    return pos,neg,neutral

def eliminate(F,k):
    n=width(F);assert 1<=k<=n
    pos,neg,neu=parts(F,k)
    # Exact complete Davis–Putnam resolvent list, deterministic literal order.
    G=[[down(x,k) for x in c] for c in neu]
    G.extend([list(dict.fromkeys(down(x,k) for x in p+q)) for p in pos for q in neg])
    if n>1:G.append([n-1,-(n-1)])  # pay all remaining coordinate widths
    assert width(G)==n-1
    return G

def lift(F,k,b):
    assert len(b)==width(F)-1
    a=list(b[:k-1])+[0]+list(b[k-1:]);pos,_,_=parts(F,k)
    a[k-1]=int(any(not cltrue(p,a) for p in pos))
    return a

def downword(a,k):return list(a[:k-1])+list(a[k:])

def ledger(A,cap):
    # One fixed canonical data-dependent schedule from A and polynomial cap.
    Fs=[A];ks=[]
    while width(Fs[-1])>1:
        F=Fs[-1];n=width(F)
        k=min(range(1,n+1),key=lambda k:(len(parts(F,k)[0])*len(parts(F,k)[1])+len(parts(F,k)[2]),k))
        G=eliminate(F,k)
        if len(raw(G))>cap:break
        Fs.append(G);ks.append(k)
    return Fs,ks

def recover(Fs,ks,j,b):
    if not sat(Fs[j],b):return None
    for l in range(j-1,-1,-1):
        b=lift(Fs[l],ks[l],b)
        assert sat(Fs[l],b)
    return b

def decoder(Fs,ks,w):
    # In real checker Fs,ks computed from A_m; no F/c parameter.
    for j,B in enumerate(Fs):
        k=width(B)
        for t in range(len(w)-k+1):
            b=w[t:t+k];a=recover(Fs,ks,j,b)
            if a is not None:return a
    return None

def ordered_parse(w):
    a=Q.unmark(w)
    if a is None or len(a)%3:raise ValueError('raw')
    toks=[4*a[i]+2*a[i+1]+a[i+2] for i in range(0,len(a),3)];j=0;out=[]
    while j<len(toks):
        if toks[j]!=0:raise ValueError('open')
        j+=1;c=[]
        while j<len(toks) and toks[j]!=1:
            sg=toks[j];j+=1;k=j
            if sg not in (2,3):raise ValueError('sign')
            while j<len(toks) and toks[j]==4:j+=1
            if j==k or j>=len(toks) or toks[j]!=5:raise ValueError('name')
            c.append((j-k)*(1 if sg==2 else -1));j+=1
        if j>=len(toks):raise ValueError('close')
        j+=1;out.append(c)
    return out

def bad(F,Fs):
    # Native CNF stating F is satisfied and EVERY candidate reduced anchor
    # window fails. Each clause status has exact biconditional definition.
    f=ordered_parse(F);G=[list(c) for c in f];n=width(f);V={};z=n
    for j,B in enumerate(Fs):
        for t in range(max(0,n-width(B)+1)):
            vs=[]
            for c in B:
                z+=1;vs.append(z);sc=shift(c,t)
                G.extend([[-x,z] for x in sc]);G.append([-z]+sc)
            G.append([-v for v in vs]);V[j,t]=vs
    return raw(G),V

def verify(F,Fs,p):
    try:return check_er_native(bad(F,Fs)[0],p)
    except (ValueError,IndexError,AssertionError):return False

def direct(Fs,j):
    # F is the actual resolution reduct, not an inserted anchor clause.
    F=Fs[j];G,V=bad(raw(F),Fs);P=RUP(G)
    for v in V[j,0]:P.prove((v,))
    p=P.finish();assert verify(raw(F),Fs,p);return p,P

def contextual(Fs,choices,space=0):
    n=max(t+width(Fs[j]) for j,t in choices)+space
    ys=list(range(n+1,n+1+len(choices)));F=[ys]
    for (j,t),y in zip(choices,ys):F.extend([[-y]+shift(c,t) for c in Fs[j]])
    return F,ys

def context_proof(Fs,F,choices,ys):
    G,V=bad(raw(F),Fs);P=RUP(G)
    for (j,t),y in zip(choices,ys):
        for v in V[j,t]:P.prove((-y,v))
        P.prove((-y,))
    p=P.finish();assert verify(raw(F),Fs,p);return p,P

def disj(F,G):
    k=max(width(F),width(G))+1
    return [[k]+c for c in F]+[[-k]+c for c in G]+[[k,-k]]
def family(Fs):
    r=[[]]
    for f in reversed(Fs):r=disj(f,r)
    return r
def paths(Fs):
    if not Fs:return [[]]
    k=max(width(Fs[0]),width(family(Fs[1:])))+1
    return [[-k]]+[[k]+p for p in paths(Fs[1:])]
def inject(Fs,j,w):
    k=max(width(Fs[0]),width(family(Fs[1:])))
    a=inject(Fs[1:],j-1,w) if j else list(w)
    return a+[0]*(k-len(a))+[int(j!=0)]

def outer_proof(Fs,items):
    rows=[r for r,c,y in items];G,V=bad(raw(family(rows)),Fs);P=RUP(G);ps=paths(rows)
    for (row,choices,ys),p in zip(items,ps):
        no=tuple(-x for x in p)
        if choices is None:P.prove(no);continue # actual absolute local contradiction
        for (j,t),y in zip(choices,ys):
            for v in V[j,t]:P.prove(no+(-y,v))
            P.prove(no+(-y,))
        P.prove(no)
    P.prove(tuple(-x for x in ps[-1]));p=P.finish();assert verify(raw(family(rows)),Fs,p)
    return p

if __name__=='__main__':
    # Genuine resolvent forms (not split duplicate-clause auxiliaries).
    As=[[[1,-2],[-1,3],[2,4],[-3,-4]], [[1,2],[-1,3],[-2,4],[-3,-4],[2,-3]], [[1,2],[-1,-2],[2,3],[-3,4],[-4,5],[-5,1]]]
    exact=liftchecks=short=rows=proofbits=rawbits=badbits=mixed=mixbits=mixproof=tamper=0
    for A in As:
        assert any(sat(A,a) for a in product((0,1),repeat=width(A)))
        Fs,ks=ledger(A,100000)
        assert len(Fs)>=2
        for j,k in enumerate(ks):
            F,G=Fs[j:j+2]
            for b in product((0,1),repeat=width(G)):
                vals=[sat(F,list(b[:k-1])+[v]+list(b[k-1:])) for v in (0,1)]
                assert sat(G,b)==any(vals);exact+=1
                if sat(G,b):assert sat(F,lift(F,k,b));liftchecks+=1
            for a in product((0,1),repeat=width(F)):
                if sat(F,a):assert sat(G,downword(a,k));exact+=1
        for j,B in list(enumerate(Fs))[1:]:
            p,P=direct(Fs,j);rows+=1;proofbits+=len(p);rawbits+=len(raw(B));badbits+=len(bad(raw(B),Fs)[0])
            for b in product((0,1),repeat=width(B)):
                if sat(B,b):
                    assert len(b)<width(A) and sat(A,decoder(Fs,ks,b));short+=1
            assert not verify(raw(B),Fs,p[:-1]+bytes([1-p[-1]]));tamper+=1
        choices=[(1,0),(len(Fs)-1,3)];F,ys=contextual(Fs,choices,1);p,P=context_proof(Fs,F,choices,ys)
        rows+=1;proofbits+=len(p);rawbits+=len(raw(F));badbits+=len(bad(raw(F),Fs)[0])
        items=[(F,choices,ys),([[1],[-1]],None,None),(F,choices,ys)]
        rf=family([r for r,c,y in items]);q=outer_proof(Fs,items);mixbits+=len(raw(rf));mixproof+=len(q)
        for j,t in choices:
            a=next(list(b) for b in product((0,1),repeat=width(Fs[j])) if sat(Fs[j],b))
            w=[0]*width(F);w[t:t+len(a)]=a;w[ys[choices.index((j,t))]-1]=1
            assert sat(F,w) and sat(A,decoder(Fs,ks,w))
            for i in (0,2):
                ext=inject([r for r,c,y in items],i,w);assert sat(rf,ext) and sat(A,decoder(Fs,ks,ext));mixed+=1
    print('exact native DP iff/forward checks',exact,'reverse checks',liftchecks,'strictly shorter genuine anchor-witness decodes',short)
    print('actual native proof-generated reduct/context rows',rows,'raw bits',rawbits,'bad implication bits',badbits,'accepted original ER proof bits',proofbits,'tamper rejects',tamper)
    print('mixed historical residual witness lifts',mixed,'residual bits',mixbits,'single native implication proofs',mixproof)
