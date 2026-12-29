from pathlib import Path
from itertools import product
from copy import deepcopy
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
q=64;k=3;b=N.width(q);R=b+22;start=q+1;scans=4*3**5;length=start+q*scans*R+1
u=Q.mark((1,))
Fpos=tuple(N.encode_formula([[(0,1)]]));Fneg=tuple(N.encode_formula([[(0,0)]]))
Fbad=tuple(N.encode_formula([[(0,1)],[(0,0)]]))
W={Fpos:(1,),Fneg:(0,)}
class UnsafeObservation(Exception):pass
class Lazy:
    def __init__(self):
        self.ids={():1};self.rev={1:()};self.ghost=set();self.owner={};self.log=[]
        self.allocated_by_read=0;self.total_reads=0
    def allocate(self,p):
        if p not in self.ids:
            s=next(i for i in range(2,q) if i not in self.rev and i not in self.ghost)
            self.ids[p]=s;self.rev[s]=p
        return self.ids[p]
    def insert(self,F,w):
        if F in self.owner:
            assert self.owner[F]==w;return
        for i in range(1,len(F)+1):self.allocate(F[:i])
        self.owner[F]=w
    def row(self,s,a,w):
        if s==0:dest=1 if a==0 else q+1
        elif s in self.rev:
            p=self.rev[s]
            if a==3:dest=q if self.owner.get(p) is not None else q+1
            elif a in (1,2):dest=self.ids.get(p+(a-1,),q+1)
            else:dest=q+1
        else:dest=s
        return N.Row(dest,tuple(w)+(2,)+(1,)*5)
    def read(self,i):
        assert 0<=i<length
        self.total_reads+=1
        if i<q:v=1
        elif i==q:v=0
        elif i==length-1:v=1
        else:
            rid,bit=divmod(i-start,R);s,scan=divmod(rid,scans);a,wno=divmod(scan,3**5)
            w=[0]*5
            for j in reversed(range(5)):wno,w[j]=divmod(wno,3)
            if s!=0 and s not in self.rev and s not in self.ghost:self.ghost.add(s)
            if s in self.rev and bit<b:
                p=self.rev[s]
                if a in (1,2):
                    n=len(self.ids);self.allocate(p+(a-1,));self.allocated_by_read+=len(self.ids)-n
                elif a==3 and p not in self.owner:
                    if N.bits(q,b)[bit]!=N.bits(q+1,b)[bit]:raise UnsafeObservation((p,bit))
            row=self.row(s,a,w)
            vals=N.bits(row.dest,b)+tuple(z for a0 in row.actions for z in N.bits(a0,2));v=vals[bit]
        self.log.append((i,v));return v
    def compile(self):
        rs=tuple(self.row(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
        E=bytearray(N.serialize(rs,q,5));assert len(E)==length and N.parse(E,5)==(q,rs)
        assert all(E[i]==v for i,v in self.log)
        return E,rs
def rowindex(s,a):return start+N.scan_index(s,a,(0,)*5)*R
def read_dest(read,s,a):return sum(read(rowindex(s,a)+i)<<(b-1-i) for i in range(b))
def follow(read,F):
    s=read_dest(read,0,0)
    for a in F:s=read_dest(read,s,a+1)
    return s
def gen(i,entries,packets,read):
    # Real direct code bit observations, selected adaptively by route state.
    assert read(q)==0
    if i==0:
        # Inspect both an untouched state and future trie child route.
        read(rowindex(62,3)+b-1)
        s=read_dest(read,read_dest(read,0,0),2)
        return Fpos if s%2==0 else Fneg
    F0=entries[0][0]
    s=follow(read,F0)
    yes=read_dest(read,s,3)==q
    assert yes==bool(Q.fields(packets[0])[1][0])
    if i==1:
        # More prospective direct transition inspection creates a live
        # branch and stable code data, regardless of later actual key use.
        read_dest(read,read_dest(read,0,0),1)
        return (Fneg if F0==Fpos else Fpos) if yes else Fbad
    if not yes:return F0
    s1=follow(read,entries[1][0]);yes1=read_dest(read,s1,3)==q
    assert yes1==bool(Q.fields(packets[1])[1][0])
    return Fbad if yes1 else entries[1][0]
def packet(F,w,E,rs):
    M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)]);H=[P.snap(M)]
    while M.s<q:
        M.step();H.append(P.snap(M));assert M.t<=len(F)+2
    assert H[-1][1]==q+(w is None)
    z=bytes(Q.packet(P.build(E,F,H,1,w)))
    assert Q.qcheck(E,u,Q.mark(F),b'',z,(q,rs))
    return z
def allpack(entries,E,rs):return [packet(F,w,E,rs) for F,w in entries]
stable=0;appendchecks=0;requeries=0;readchecks=0;promotions=0;signs=[]
def extend(state,entries,pre,committed,stage_logs):
    global stable,appendchecks
    while len(entries)<k:
        i=len(entries);n0=len(state.log)
        F=gen(i,entries,committed,state.read)
        stage_logs.append(list(state.log[n0:]));pre.append(deepcopy(state))
        w=state.owner.get(F);state.insert(F,w);entries.append((F,w))
        E,rs=state.compile();now=allpack(entries,E,rs);assert now[:-1]==committed
        stable+=len(committed);appendchecks+=1;committed=now
    return state,entries,pre,committed,stage_logs
state,entries,pre,pp,stage_logs=extend(Lazy(),[],[],[],[])
while True:
    E,rs=state.compile();assert allpack(entries,E,rs)==pp
    # Independently re-run all stage generators on the FINAL literal E,
    # no lazy extension at all. Their adaptive bit transcripts must agree.
    for i in range(k):
        log=[]
        def fixed_read(j):
            v=E[j];log.append((j,v));return v
        F=gen(i,entries[:i],pp[:i],fixed_read)
        assert F==entries[i][0] and log==stage_logs[i]
        requeries+=1;readchecks+=len(log)
    code=sum((w is not None)<<(k-i-1) for i,(F,w) in enumerate(entries))
    assert not signs or code>signs[-1];signs.append(code)
    last=entries[-1][0];ch=[b'',b'',Q.mark(W[last]) if last in W else b'']
    bad=[min(i for i,(G,_) in enumerate(entries) if G==F) for (F,w),c in zip(entries,ch) if w is None and Q.val(Q.mark(F),c)]
    if not bad:
        assert all(Q.qcheck(E,u,Q.mark(F),c,z,(q,rs)) for (F,w),c,z in zip(entries,ch,pp))
        break
    j=min(bad);F=entries[j][0]
    c=next(c for (G,w),c in zip(entries,ch) if G==F and Q.val(Q.mark(G),c))
    # Retain query j's own actual observations and its prior-prefix
    # stable code allocations; terminal dest of this new owner was not read.
    state=deepcopy(pre[j]);state.insert(F,tuple(Q.unmark(c)))
    new=entries[:j]+[(F,tuple(Q.unmark(c)))]
    EE,rr=state.compile();p1=allpack(new,EE,rr)
    assert p1[:j]==pp[:j];stable+=j;promotions+=1
    state,entries,pre,pp,stage_logs=extend(state,new,pre[:j+1],p1,stage_logs[:j+1])
print('actual lazy direct-inspection trie',promotions,'promotions lex',signs,'append checks',appendchecks,'stable full Q prefix checks',stable)
print('final actual code requery checks',requeries,'adaptive exact bit checks',readchecks,'retained ghost states',len(state.ghost),'read-created trie nodes',state.allocated_by_read,'full packet bits',sum(map(len,pp)),'final Q',len(pp))
# Sign-sensitive unowned terminal read is genuinely excluded; the two
# real completions differ at precisely this actual destination bit.
S=Lazy();s=follow(S.read,Fpos)
idx=rowindex(s,3)+b-1
try:S.read(idx);raise AssertionError('should reject unowned terminal sign')
except UnsafeObservation:pass
A=deepcopy(S);A.insert(Fpos,None);EA,_=A.compile()
B=deepcopy(S);B.insert(Fpos,(1,));EB,_=B.compile()
assert EA[idx]!=EB[idx]
print('actual unowned terminal sign observation barrier',EA[idx],EB[idx])
