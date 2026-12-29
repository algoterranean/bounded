from privateclock import *
# Reuse exact grammar/evaluation primitives (definitions only, not old heavy controls).
p=cont/'C2329_C2336/ROOT2335/control.py'
exec(p.read_text().split('# Actual native constant public projection')[0])
# Projection differs only in public tape selection (index4) and supports YES.
def projected_row(q,n,T,r):
    t,s,h,H,C=r
    return cat(run(0,q+2),one(n+2,h),run(0,4*(T+1)),one(T+1,H[4]),
               run(0,8*(T+1)),sparse(C[4],T))
def both(q,n,d,T,rows,yes,w):
    stride=q+2+n+2+15*(T+1);LT=(q+2)*N.width(q)+(T+1)*stride+1
    LC=(d+1)*(T+1)+1
    r=cat(*(projected_row(q,n,T,x) for x in rows),power(projected_row(q,n,T,rows[-1]),T+1-len(rows)))
    trace=cat(lit(tuple(x for a in range(q+2) for x in N.bits(a,N.width(q)))),r,lit((1,)))
    cs=[];v=1
    for _ in range(d+1):cs.append(one(T+1,v));v=min(T,(n+2)*v)
    clock=cat(*cs,lit((1,)))
    def frame(x,l):return cat(run(1,l),lit((0,)),x)
    ts=Q.intbits(T);a=Q.mark(w if yes else ())
    return cat(frame(lit(ts),len(ts)),frame(lit((int(yes),)),1),frame(trace,LT),frame(clock,LC),frame(lit(a),len(a)),lit((1,)))
def project_actual(E,u,F,z):
    c=Q.decode(E,F,u,z);assert c
    q,T,n=c.q,c.t,c.n
    out=bytearray(c.trace);header=(q+2)*N.width(q);stride=q+2+n+2+15*(T+1)
    for i in range(T+1):
        p=header+i*stride
        out[p:p+q+2]=bytearray(q+2)
        p+=q+2+n+2
        out[p:p+4*(T+1)]=bytearray(4*(T+1))
        p+=5*(T+1)
        out[p:p+8*(T+1)]=bytearray(8*(T+1))
    b=bytearray()
    for field in (Q.intbits(T),bytearray([int(c.yes)]),out,c.clock,c.assignment):b.extend(Q.frame(field))
    return Q.mark(b)
def source(target):
    names=tuple(range(target+2))
    def step(s,a,w):
        if s<target:return s+1,w,2,(1,1)
        if s==target:
            if a==2:return target+1,w,1,(1,1)
            return False,w,1,(1,1)
        return True,w,1,(1,1)
    return names,step
# Exact private terminal checks; source target reads first copied raw bit.
phys=0
for k in (1,2,3):
    E,ep,u,marker=compile_private(k,*source(1))
    for m in range(2,7):
        for bit in (0,1):
            F=Q.mark((bit,)+(0,)*(m-1))
            # name 'run' is grammar run after old primitive definitions; import physical
            from privateclock import run as actual
            _,prefix,yes,T=actual(E,ep,u,marker,F,k,False)
            assert yes==(bit==1 and m**k>=3)
            phys+=1
print('actual private synchronous frozen-public terminals',phys,flush=True)
# Same actual code, legal raw unit signs, true YES/NO projection using own
# actual canonical assignment; forecast both signs at same prefix BEFORE private run.
E,ep,u,marker=compile_private(1,*source(6));q=ep[0];d=len(Q.unmark(u));ops=bits=0
for bit in (0,1):
    F=Q.mark(N.encode_formula([[(0,bit)]]));n=len(Q.unmark(F))
    z,pre,yes,T=actual(E,ep,u,marker,F,1,True,(bit,))
    # Source sees sign low bit; negative truth0 -> YES; truth1 -> NO.
    assert yes==(bit==0)
    assert Q.val(F,Q.mark((bit,))) and Q.qcheck(E,u,F,Q.mark((bit,)),z,ep)==yes
    proj=project_actual(E,u,F,z)
    g=both(q,n,d,T,pre,yes,(bit,))
    assert expand(g)==proj
    for mod in (4,8,9):
        v,c=evalgram(g,mod);assert v==prodword(proj,mod);ops+=c;bits+=len(z)
    print('actual signed high projection',yes,'exact elapsed',T,'prefix rows',len(pre),'Q bits',len(z),flush=True)
print('actual dual sign ordered products',6,'grammar multiplies',ops,'direct bits',bits,flush=True)
# Virtual input boundary clamp and old preparation-spare clear check.
def boundary_source(s,a,w):
    if any(w):return False,w,1,(1,1)
    if s=='go':
        return ('right',w,2,(1,1)) if a==3 else ('go',w,2,(1,1))
    if s=='right':return ('back',w,0,(1,1)) if a==3 else (False,w,1,(1,1))
    if s=='back':
        return ('left',w,0,(1,1)) if a==0 else ('back',w,0,(1,1))
    if s=='left':return ('first',w,2,(1,1)) if a==0 else (False,w,1,(1,1))
    return a==2,w,1,(1,1)
E,ep,u,marker=compile_private(2,('go','right','back','left','first'),boundary_source)
ct=0
for m in range(4,7):
    for bit in (0,1):
        F=Q.mark((bit,)+(1,)*(m-1))
        _,pre,yes,T=actual(E,ep,u,marker,F,2,False)
        assert yes==bool(bit);ct+=1
print('actual private copied-input boundary/clamp and clear controls',ct,flush=True)
