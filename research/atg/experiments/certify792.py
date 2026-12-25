#!/usr/bin/env python3
"""E792 signed insertion/replay fixture and genuine sound resolution checks.
Event logs are abstract high-level execution records, NOT native H."""
from pathlib import Path
from itertools import product
import hashlib, random, sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf, parse, V

def ints(xs): return ''.join('1'*v+'0' for v in xs)
def cert(steps):
    # op 0: original clause index; op 1: two earlier proof indexes, positive pivot.
    return ''.join(str(s[0])+ints(s[1:]) for s in steps)
def check(F,c):
    try: clauses,_=parse(F)
    except ValueError: return False
    if set(c)-set('01'):return False
    p=0; out=[]
    def read():
        nonlocal p
        z=c.find('0',p)
        if z<0: raise ValueError('truncated unary field')
        v=z-p; p=z+1
        return v
    try:
        while p<len(c):
            op=c[p];p+=1
            if op=='0':
                i=read()
                if i>=len(clauses):return False
                new=set(clauses[i])
            else:
                i,j,v=read(),read(),read()
                if i>=len(out) or j>=len(out) or not v:return False
                P,Q=out[i],out[j]
                if v not in P or -v not in Q:return False
                new=(P-{v})|(Q-{-v})
            out.append(new)
    except ValueError:return False
    return bool(out) and not out[-1]

def brute(F):
    try: _,n=parse(F)
    except ValueError:return False
    return any(V(F,''.join(a)) for a in product('01',repeat=n))
N=cnf([[1],[-1]])
M=cnf([[]])
P=cnf([[2]])
C=cnf([[-3]])
A=cnf([[4]])
U=cnf([[5]])
PFC=cert([(0,0),(0,1),(1,0,1,1)])
assert check(N,PFC) and check(M,cert([(0,0)]))
names={N:'N',M:'M',P:'P',C:'C',A:'A',U:'U'}
good={P:'01',C:'000',A:'0001',U:'00001'}
bad={N:'',M:'',P:'00',C:'001',A:'0000',U:'00000'}

def probe(raw,K):
    i=0
    while i<min(len(raw),len(K)) and raw[i]==K[i]:i+=1
    return raw==K, i+1

class Reply:
    def __init__(self,K,record=None,H=None):
        self.K,self.record,self.H=K,record,H
    def signed(self):
        if self.H is not None:
            # Genuine literal active execution data are actually consulted.
            assert self.H[-1]==('terminal',self.K,*self.record)
            assert any(e[:2]==('match',self.K) and e[2] for e in self.H)
            assert any(e[0]=='candidate' for e in self.H[:-1])
        return self.record is not None
    def positive(self):
        return self.signed() and self.record[0]=='YES'
    def certified_no(self):
        return self.signed() and self.record[0]=='CERT-NO'

def term(i,H):
    if i==0:return N,bad[N]
    if i==1:
        K=C if H[0].certified_no() else P
        return K,good[K]
    if i==2:return N,PFC if H[1].positive() else bad[N]
    if i==3:return M,bad[M]
    if i==4:return A,good[A] if H[0].certified_no() and H[3].certified_no() else bad[A]
    if i==5:return U,bad[U]
    raise AssertionError(i)

def run(raw,policy,h):
    L={}; R={}; trace=[]; events=[]; passes=0
    def finish(K,rec):
        trace.append(('terminal',K,*rec))
        return dict(result=rec,trace=tuple(trace),ledger=L,records=R,events=events,passes=passes)
    def materialize(K):
        assert K in L and K not in R and len(R)<h
        actual=run(K,policy,h)
        assert actual['result']==L[K]
        if L[K][0]=='YES':assert V(K,L[K][1])
        else:assert not brute(K)
        H=actual['trace'];R[K]=H
        trace.append(('materialize',K,hashlib.sha256(repr(H).encode()).hexdigest()))
        events.append((names[K],L[K][0],len(H),passes))
    while True:
        passes+=1;trace.append(('pass',passes));H=[];restart=False
        assert passes<50
        for i in range(6):
            K,a=term(i,H);trace.append(('candidate',i,K,a))
            if K not in L:
                rec=None
                if V(K,a):rec=('YES',a)
                elif check(K,a):rec=('CERT-NO','')
                elif K==M and any(not c for c in parse(K)[0]):rec=('CERT-NO','')
                if rec is not None:
                    L[K]=rec;trace.append(('insert',K,*rec))
                    same,steps=probe(raw,K);trace.append(('match',K,same,steps))
                    if same:return finish(K,rec)
                    if policy=='first' and len(R)<h:materialize(K)
                    restart=True;break
            elif policy=='bind' and K not in R and len(R)<h:
                materialize(K);restart=True;break
            H.append(Reply(K,L.get(K),R.get(K)))
        if not restart:
            assert len(H)==6
            return finish(raw,('PENDING-NO',''))

for policy,h in [('first',8),('bind',8),('bind',1),('bind',2)]:
    D=run('0'*500,policy,h)
    assert D['result']==('PENDING-NO','')
    assert list(D['ledger'])==[P,N,C,M,A]
    assert U not in D['ledger'] and brute(U)
    assert D['ledger'][N][0]==D['ledger'][M][0]=='CERT-NO'
    assert D['ledger'][P][0]==D['ledger'][C][0]==D['ledger'][A][0]=='YES'
    for K,rec in D['ledger'].items():
        actual=run(K,policy,h);assert rec==actual['result']
        if K in D['records']:assert actual['trace']==D['records'][K]
        if rec[0]=='YES':assert V(K,rec[1])
        else:assert not brute(K)
    assert run(U,policy,h)['result']==('PENDING-NO','')
    if h==8:assert set(D['records'])==set(D['ledger'])
    print('E792',policy,h,'insert signs',[(names[K],r[0]) for K,r in D['ledger'].items()],
          'replays',D['events'],'passes',D['passes'],'PASS')

rng=random.Random(792)
Ncheck=0
# Exhaust every certificate bit word through 11 bits on a SAT and two UNSAT inputs,
# and random longer proof words on genuine random native CNFs.
for F in [P,N,M,cnf([]),cnf([[1,-1]])]:
    for n in range(12):
        for bits in product('01',repeat=n):
            c=''.join(bits); accepted=check(F,c); Ncheck+=1
            if accepted:assert not brute(F)
for _ in range(2000):
    F=cnf([[rng.choice((-1,1))*rng.randrange(1,4) for _ in range(rng.randrange(4))]
           for _ in range(rng.randrange(5))])
    c=''.join(rng.choice('01') for _ in range(rng.randrange(30)))
    accepted=check(F,c);Ncheck+=1
    if accepted:assert not brute(F)
print('E792 resolution finite soundness control',Ncheck,'certificate checks PASS')
