from pathlib import Path
from itertools import product,combinations
import random
C=Path(__file__).resolve().parents[2]
p=C/'C2217_C2224/G2220/check.py';env={'__file__':str(p)}
exec(p.read_text().split('for m in (3,4,8,12,24,48):')[0],env)
edge,data,selector,encode,val,identity,N,Q,bits,rawlabels,yes,packet=(
 env[k] for k in ('edge','data','selector','encode','val','identity','N','Q','bits','rawlabels','yes','packet'))
p=C/'C2217_C2224/R2217/check.py';env2={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2217)')[0],env2)
mul,add,indicator,ev=(env2[k] for k in ('mul','add','indicator','ev'))

def family(kind,n):
    # Each group has independent product u_i=a_i*b_i.
    # Cycle statuses u_i+u_(i+1), simplex statuses seven forms per block.
    h=2*n if kind=='cycle' else 6*n
    forms=[(i,(i+1)%n) for i in range(n)] if kind=='cycle' else [
        tuple(3*i+j for j in range(3) if mask>>j&1) for i in range(n) for mask in range(1,8)]
    q=len(forms);m=1+h+q
    E=[edge(0,1,m)]
    fs=[];statuses=[]
    for j,I in enumerate(forms):
        sidx=1+h+j;statuses.append(sidx)
        A=list(identity(m)[0]);A[0]^=1<<sidx
        B=(1,)+(0,)*(m-1)
        ctrl=[1+2*i+k for i in I for k in (0,1)]
        table=tuple(sum(((a>>(2*i))&1)*((a>>(2*i+1))&1) for i in range(len(I)))%2 for a in range(1<<len(ctrl)))
        E.append(edge(1,0,m,A,B=B,L=tuple(1<<i for i in ctrl),table=table))
        fs.append({(1<<(2*i))|(1<<(2*i+1)) for i in I})
    return m,E,h,fs,statuses

def certificate(h,fs,s,d):
    n=len(fs)
    P=indicator([{1<<(h+i)} for i in range(n)],s,d)
    Q=P.copy();rhs=set();multipliers=[]
    for i,f in enumerate(fs):
        u=1<<(h+i)
        # derivative w.r.t current status variable; replace status by actual
        # degree-2 Boolean f_i. q_i contains other variables only.
        qi={m^u for m in Q if m&u}
        left={m for m in Q if not m&u}
        Q=add(left,mul(qi,f))
        rhs=add(rhs,mul(qi,add({u},f)))
        multipliers.append(qi)
    assert Q==set() and rhs==P
    D=(1<<s)-1
    assert all(k.bit_count()<=D for k in P)
    assert all(k.bit_count()<=2*(D-1) for q in multipliers for k in q)
    if s==1:assert all(a=={0} for a in multipliers)
    else:
        assert any(k.bit_count()==3 for k in P)
        assert any(any(x for x in a) for a in multipliers)
    return len(P),sum(map(len,multipliers)),max((k.bit_count() for q in multipliers for k in q),default=0)

for kind,ns in [('cycle',(3,4,8,16,32,64)),('simplex',(1,2,4,8,12))]:
    for n in ns:
        m,E,h,fs,sts=family(kind,n);q=len(fs)
        D,P,eq,ctr=data(m,2,E)
        # Literal G2220 gauge: exactly eta_i=s_i, all controls independent.
        assert {a for a,b in eq if a or b}=={(1<<sts[i])|(1<<(m+i)) for i in range(q)}
        assert all(not b for a,b in eq)
        full=len(selector(eq,ctr));assert full==h
        # Missing enough guards permits exact target in the relaxation:
        # controls zero, set omitted statuses to 1, and use eta=status.
        miss=1 if kind=='cycle' else 2
        groups=[tuple(range(miss)),tuple(range(q-miss,q))]
        for omitted in groups:
            root=sum(1<<sts[i] for i in omitted)
            X=root+sum(1<<(m+i) for i in omitted)
            assert all((a&X).bit_count()%2==b for a,b in eq)
            assert all(i in omitted or val([E[i+1]],[root,root]) for i in range(q))
            assert sum(root>>j&1 for j in sts)==miss
        # For simplex all negative selected subsets may omit at most one.
        if kind=='simplex':
            assert all(len(selector(eq,[c for j,c in enumerate(ctr) if j!=i+1]))==h for i in range(q))
        Psize,Msize,maxdeg=certificate(h,fs,1 if kind=='cycle' else 2,miss)
        print('actual near-permutation',kind,n,'root bits',m,'statuses',q,'static h',h,'target monomials',Psize,'total multiplier monomials',Msize,'max degree',maxdeg)

def count_cnf(m,E,sts,d):
    c=encode(m,2,E)
    width=len(sts).bit_length()
    z=c.gate((),lambda:0);reg=[z]*width
    for f in sts: # root status bits
        carry=f;out=[]
        for a in reg:
            out.append(c.gate((a,carry),lambda x,y:x^y))
            carry=c.gate((a,carry),lambda x,y:x&y)
        reg=out
    c.C.extend(((a,d>>i&1),) for i,a in enumerate(reg))
    return c
rng=random.Random(2225);E0,ep=yes()
stats=dict(rawtests=0,qs=0,negative=0,maxraw=0)
for kind,n in (('cycle',3),('simplex',1)):
    m,E,h,fs,sts=family(kind,n)
    for d in ((1,2) if kind=='cycle' else (2,4)):
        c=count_cnf(m,E,sts,d);F=c.raw();stats['maxraw']=max(stats['maxraw'],len(F));good=0;rec=None
        for a in range(1<<h):
            root=a<<1
            s=[ev(f,a) for f in fs]
            root+=sum(b<<idx for b,idx in zip(s,sts))
            assert val(E,[root,root])
            # actual complete gate output and historical Val both checked.
            # Selected roots all test certified status level.
            for lab in ((root,root), (root^(1<<sts[a%len(sts)]),root^(1<<sts[a%len(sts)]))):
                z=c.assignment(rawlabels(m,lab))
                ok=val(E,list(lab)) and sum(lab[0]>>i&1 for i in sts)==d
                assert N.raw_verify(F,z)==ok
                stats['rawtests']+=1
                if ok:
                    good+=1
                    if rec is None:rec=packet(E0,ep,F,z);stats['qs']+=1
        if d in (1,2) and (kind,d)!=('cycle',2):assert good==0;stats['negative']+=1
        print('actual status target',kind,d,'valid diagnostic roots',good,'raw bits',len(F))
print('actual raw nonlinear status tests',stats)
