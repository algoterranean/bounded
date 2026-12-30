from clocked import *
# Toy source reads a fixed actual input bit, halts immediately on 0 or waits
# one extra source step on 1. The synchronous total clock must mask that.
def source(target):
    names=tuple(range(target+2))
    def step(s,a,w):
        if s<target:return s+1,w,2,(1,1,1)
        if s==target:
            if a==2:return target+1,w,1,(1,1,1)
            return False,w,1,(1,1,1)
        return True,w,1,(1,1,1)
    return names,step

# Exact time controls include malformed marked raw, empty, same-length
# branch-sensitive inputs and multiple clock exponents.
phys=0;qb=0;qc=0
for k in (1,2,3):
    E,ep,u,s=compile_clock(k,*source(1))
    for m in range(0,7):
        for bit in (0,1):
            raw=(bit,)+(0,)*(m-1) if m else ()
            full=k==1 and m in (3,4)
            v,z,T=simulate(E,ep,u,s,raw,k,full)
            # branch bit available only if clock gives enough source steps
            B=m**k;expected=bit if m and B>=3 else 0
            assert v==expected
            phys+=1
            if z is not None:qc+=1;qb+=len(z)
print('actual synchronous exact time native terminals',phys,'complete Q',qc,'bits',qb,flush=True)
# Same actual E,d, raw length and known elapsed; legal unit sign bit at
# sixth input position differs. Read exactly one final packed NO trace bit.
E,ep,u,s=compile_clock(1,*source(6))
results=[]
for bit in (0,1):
    F=Q.mark(N.encode_formula([[(0,bit)]]));raw=Q.unmark(F)
    v,z,T=simulate(E,ep,u,s,raw,1,True)
    assert Q.val(F,Q.mark((bit,))) and not Q.qcheck(E,u,F,Q.mark((bit,)),z,ep)
    results.append((v,T,len(z)))
assert results[0][0]!=results[1][0] and results[0][1:]==results[1][1:]
print('actual same-clock legal raw final bit',results,'exact elapsed',results[0][1],flush=True)
# Exact compact random access to arbitrary length-only setup row/cell
# without allocating the clock. Compare complete native snapshots on
# small m,k and directly address enormous stage with binary arithmetic.
checks=rowschecked=0
for k in (1,2,3):
    names,step=source(1);E,ep,u,spare=compile_clock(k,names,step);q,rs=ep
    state_names=[('init',i) for i in range(3)]+[('phase',j,p) for j in range(k) for p in ('start','loop','copy','rewsrc','rewdest','rewinput')]+[('sim',s) for s in names]+[('idle',0),('idle',1)]
    for m in (2,3,4):
        raw=(1,)*m;M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
        prep=exact_T(m,k)-m**k-1
        while M.t<=prep:
            row=setup_row(m,k,M.t);assert row is not None
            state,inp,H,C,origin=row
            if state==('sim',None):state=('sim',names[0])
            assert state_names[M.s]==state and M.h==inp and tuple(M.head)==H
            for tape in (0,1):
                for j in range(m**k+2):
                    assert M.tapes[tape].get(j,0)==setup_cell(C[tape],j,origin)
                    checks+=1
            rowschecked+=1
            if M.t==prep:break
            M.step()
print('actual compact clock-setup row checks',rowschecked,'exact tape-cell checks',checks,flush=True)
m=10**5;k=8;T=exact_T(m,k);prep=T-m**k-1
row=setup_row(m,k,prep-10);assert row is not None
print('compact enormous setup address exact elapsed bitlength',T.bit_length(),'address bitlength',(prep-10).bit_length(),'row state',row[0],flush=True)
