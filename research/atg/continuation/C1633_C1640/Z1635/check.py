from itertools import product
# Tiny invertible triangular transform, deliberately NOT secure.
def g(x):return tuple(x[i]^x[i+1] for i in range(len(x)-1))+(x[-1],)
def cnf(y,offset=0):
    n=len(y); C=[]
    for i in range(n-1):
        a,b,z=offset+i+1,offset+i+2,offset+n+i+1
        for av,bv,zv in product((0,1),repeat=3):
            if zv!=av^bv:
                C.append(tuple(v if bit==0 else -v for v,bit in ((a,av),(b,bv),(z,zv))))
        C.append((z if y[i] else -z,))
    C.append((offset+n if y[-1] else -(offset+n),))
    return tuple(C)
def val(C,w):return all(any(w[abs(l)-1]==int(l>0) for l in c) for c in C)
raws=routes=checked=0
for n in range(2,6):
    xs=list(product((0,1),repeat=n))
    for a in xs:
        for b in xs:
            y,z=g(a),g(b)
            A0=cnf(y); F=cnf(z); G=A0+cnf(z,2*n-1)
            yw=a+y[:-1];zw=b+z[:-1]
            assert val(A0,yw) and val(F,zw) and val(G,yw+zw)
            assert g(yw[:n])==y and g(zw[:n])==z
            # Real tiny F truth table and explicit relative section to both preimages.
            # This is not EF certificate verification; direct truth-table analogue only.
            for w in product((0,1),repeat=2*n-1):
                if val(F,w):
                    assert val(G,yw+w)
                    assert g((yw+w)[:n])==y
                    routes+=1
                checked+=1
            raws+=1
# Explicit toy capped interpreter: state is tick, fixed program halts after its listed delay.
def make_trace(programs, cap):
    return [(min(delay,cap),delay<=cap,output if delay<=cap else None)
            for delay,output in programs]
def check_trace(programs,cap,trace):
    if len(trace)!=len(programs):return False
    for (delay,out),(ticks,halt,v) in zip(programs,trace):
        if ticks!=min(delay,cap) or halt!=(delay<=cap):return False
        if (halt and v!=out) or (not halt and v is not None):return False
        if halt and v==1:return False # toy C accepts exactly 1
    return True
rosters=rejects=0
for cap in range(1,8):
    for ds in product(range(1,5),repeat=3):
        for outs in product((0,1),repeat=3):
            programs=list(zip(ds,outs));trace=make_trace(programs,cap)
            ok=check_trace(programs,cap,trace)
            assert ok==(not any(d<=cap and o==1 for d,o in programs))
            if ok:
                rejects+=1
                for i,(d,o) in enumerate(programs):
                    if d<=cap:assert o==0 and trace[i][2]==o
                bad=list(trace);ticks,h,v=bad[0];bad[0]=(ticks+1,h,v)
                assert not check_trace(programs,cap,bad)
            rosters+=1
caps=0
for M in range(3,500):
    l=M.bit_length();T=1<<(l*l)
    for c in range(1,l+1):
        assert M**c<=T;caps+=1
print('disjoint actual preimage CNF pairs',raws,'F truth cells',checked,'valid relative-route projections',routes)
print('toy interpreter rosters',rosters,'valid all-reject traces',rejects,'quasipoly cap comparisons',caps)
