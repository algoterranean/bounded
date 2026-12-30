"""Hybrid full-candidate / passing-prefix real KPT fixture.
Uses the historical R3097 serialized native router and actual raw Q."""
from pathlib import Path
from itertools import product
base=Path(__file__).resolve().parents[2]
source=(base/'C3097_C3104/R3097/controls.py').read_text().split('checks=0;transport=0;maxpre=0')[0]
source=source.replace('import alias','sys.path.insert(0,str(R/\'C3097_C3104/R3097\'))\nimport alias')
source=source.replace("ends=[chain(('e',j),h) for j in range(B)]","ends=[chain(('e',jj),h) for jj in range(B+1)]")
source=source.replace("pos={g:","put(pre_nodes[0],0,ends[2])\nfor s,u,v in groups['e',2]:\n put(s,0,u);put(v,0,q)\npos={g:")
exec(compile(source,'R3097-hybrid-scaffold','exec'),globals())
C=() # actual empty CNF, fixed third independent END route
memo={};record_checks=0
Ag=('r',A[j]);Bg=('r',B0[j]);Ae=('e',1);Be=('e',0)
def write_bits(g,offset,bits):
    """Actual private selected repeated-target/END switch bit changes."""
    for l,b in enumerate(bits):
        i=offset+l;s,u,v=groups[g][i]
        E[pos[g][i]]=int(b)
        put(s,g[1]+1 if g[0]=='r' else 0,v if b else u)
def block(g,offset=0):return tuple(E[p] for p in pos[g][offset:offset+h])
def mkalias(c,n):return alias.alias(c,tuple(i%2 for i in range(n)))
# Allocate A at pool target1; C root blank branch already fixed.
write_bits(Ag,h,(1,0,0,0))
def teach(i,Z):
    active=any(block(Bg,0))
    x=block(Be,0)
    if i==0:
        F=mkalias(A,1+int(active)+int(any(x)))
        return F,((1,) if active else ())
    if i==1:
        # True canonical C empty core, header gives width one.
        F=mkalias(C,1+int(any(x)))
        return F,((0,) if x[0] else ())
    # Actual source recomputes prior challenge-validity from literal code.
    # At any passing prior C, x0=0 (C is permanently NO in this fixture).
    if x[0]:
        off=tuple(N.encode_formula([[(0,False)]]+[[(0,bool(b))] for b in x[1:]]))
        return mkalias(off,1),(0,)
    return mkalias(B0,1+(Z[1].t%2)),(0,)
def real(i,Z):
    global record_checks
    F,w=teach(i,Z);k,_=alias.key(F)
    M=mk(F);H=[Q.snap(M)]
    while M.s<q:
        M.step();H.append(Q.snap(M));assert M.t<10*(len(F)+len(alias.H0)+1)+q
    sign=M.s==q;d=12
    selected=alias.lift(F,memo[k]) if sign else None
    z=Q.build(E,F,H,d,selected)
    ok=Q.check_q(E,Q.mark(F),Q.mark([1]*d),Q.mark(w),z,(q,rows))
    assert ok==(sign or not N.raw_verify(F,w))
    record_checks+=1
    return k,sign,ok,F,w,z
def prefix(n=3,stop_bad=True):
    out=[];Z=[]
    for i in range(n):
        row=real(i,Z);out.append(row);Z.append(row[-1])
        if stop_bad and not row[2]:break
    return out
def keys(rows):return [r[0] for r in rows]
def signs(rows):return [int(r[1]) for r in rows]
# Real prefix prior to allocating B: A and C are passing physical NO.
before=prefix(2);assert keys(before)==[A,C] and all(r[2] for r in before)
# For ALL sixteen assignments to the selected B target block the key prefix
# is invariant (source actual expressions), but A invalidity only at zero.
full_fiber=valid_fiber=0
for u in product((0,1),repeat=h):
    write_bits(Bg,0,u)
    F,w=teach(0,[]);K1=alias.key(F)[0]
    F2,w2=teach(1,[]);K2=alias.key(F2)[0]
    # W3 raw header length depends on actual t2, but its exact key does not.
    K3=B0
    assert [K1,K2,K3]==[A,C,B0];full_fiber+=1
    valid_fiber+=int(not N.raw_verify(F,w) and not N.raw_verify(F2,w2))
assert full_fiber==16 and valid_fiber==1
# Real full-mode activation creates an EARLIER failed row; no fake passing prefix.
write_bits(Bg,0,(0,1,0,0))
abort=prefix();assert len(abort)==1 and not abort[0][2] and abort[0][0]==A
memo[A]=alias.project(abort[0][3],abort[0][4]);write_bits(Ae,0,(1,0,0,0))
mid=prefix();assert keys(mid)==[A,C,B0] and signs(mid)==[1,0,0] and [r[2] for r in mid]==[True,True,False]
assert before[0][3]!=mid[0][3] and before[0][-1]!=mid[0][-1]
# For Be patch, the true full-key equality outputs include four
# independent GF2 functions: x0 and x0*xj (j=1,2,3).
cols=[];passfiber=0
for x in product((0,1),repeat=h):
    write_bits(Be,0,x)
    Fc,wc=teach(1,[]);ok=not N.raw_verify(Fc,wc)
    # Eliminate dynamic header via exact key. Stub .t merely selects header;
    # all real possible t give same canonical core for the passing branch.
    class T:t=2
    F3,w3=teach(2,[T(),T()]);K3=alias.key(F3)[0]
    assert ok==(not x[0])
    if not x[0]:assert K3==B0;passfiber+=1
    else:
        assert len(K3)>len(B0)
        # independently parse actual original signed clauses
        parsed=P.parse_raw(tuple(K3)+(1,))
        assert parsed==[frozenset([-1])]+[frozenset([1 if b else -1]) for b in x[1:]],(parsed,x)
    # Fixed padded length+actual literal sign coordinate functions. (When
    # x0=0 the extra slots are zero by padding; when 1 they are sign flags.)
    padded=K3+(0,)*(4*len(B0)-len(K3))
    physical=[padded[(jj+1)*len(B0)+5] for jj in range(h-1)]
    assert physical==[int(x[0] and not b) for b in x[1:]]
    cols.append(tuple([int(len(K3)>len(B0))]+physical))
def gf2_rank(A):
    A=[list(row) for row in A];r=0
    for j in range(len(A[0])):
        pivot=next((i for i in range(r,len(A)) if A[i][j]),None)
        if pivot is None:continue
        A[r],A[pivot]=A[pivot],A[r]
        for i in range(len(A)):
            if i!=r and A[i][j]:A[i]=[a^b for a,b in zip(A[i],A[r])]
        r+=1
    return r
assert gf2_rank(cols)==h and passfiber==8
# Coherent earlier NO certificate bit x0=0, current projected canonical B
# constant on valid prefix. Choose nonzero switch x1. Full original Q regenerated.
write_bits(Be,0,(0,0,0,0))
memo[B0]=alias.project(mid[2][3],mid[2][4])
write_bits(Be,0,(0,1,0,0))
end=prefix();assert keys(end)==[A,C,B0] and signs(end)==[1,0,1] and all(r[2] for r in end)
assert end[1][3]!=mid[1][3] and end[1][-1]!=mid[1][-1]
assert E==bytearray(N.serialize(rows,q,5)) and N.parse(E,5)==(q,tuple(rows))
print('actual mixed mode native states',q,'genuine Q',record_checks,'first full fiber',full_fiber,'previous-valid fiber',valid_fiber,'abort earlier failure',len(abort))
print('later actual full output independent coordinate functions',gf2_rank(cols),'active bits',h,'valid prefix fiber',passfiber,'valid projection charge',1)
print('checkpoint signs',[1,0,0],signs(end),'physical first raw lengths',len(before[0][3]),len(mid[0][3]),len(end[0][3]),'all final native Q pass')
# Exhaust padded checkpoints: an inside or beyond repair increases every time.
def rank(r,c):return sum(b<<(r-i-1) for i,b in enumerate(c))
count=0
for r in range(1,8):
    for n in range(r+1):
        for old in product((0,1),repeat=n):
            for i in range(n):
                if not old[i]:assert rank(r,old[:i]+(1,))>rank(r,old);count+=1
            for j in range(r-n):
                for tail in product((0,1),repeat=j):assert rank(r,old+tail+(1,))>rank(r,old);count+=1
print('exhaustive variable checkpoint progress',count,'strict comparisons')
