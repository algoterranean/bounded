"""Literal native address normal forms for certified on-path source queries."""
def sign_address(A,D,g,r):
    assert 0<=g<D.D.k and 0<=r<4
    z=D.m+g
    return D.base+D.rb[-1]+D.suffix_raw(g)+len(A.P.H[D.D.claim(g)])+r*(6*z+30)+3*(6+z)+2

def source_trace_address(q,bw,D,R,u,target):
    T=D.elapsed()+R.elapsed;rl=q+2+D.n()+2+15*(T+1)
    assert 0<=u<=R.elapsed and 0<=target<q+2
    return (q+2)*bw+(D.elapsed()+u)*rl+target

def selected_sources(A,Q,C,idx,hand,q,D,R,x):
    g=x[0]^x[1];r=2*x[1]+x[2]
    b=D.bit(A,sign_address(A,D,g,r))
    # Raw token low sign bit is complementary to generated table entry.
    assert b==1^x[0]^x[3]
    if b:
        u=4+x[0]+2*x[1];v=4+(1^x[2])+2*x[3]
    else:
        u=8+x[1];v=8+x[3]  # deliberately different observation branch
    s,head=R.at(v)
    j=source_trace_address(q,Q.N.width(q),D,R,u,s)
    eq=C.tracebit(A,idx,hand,q,Q.N.width(q),D,R,j)
    assert eq==int(R.at(u)[0]==s)
    T=D.elapsed()+R.elapsed
    ci=14*(T+1)+(T-1 if eq else T)
    cl=C.clockbit(D,R,14,ci)
    assert cl==1^eq
    return b,eq,cl,j,ci,u,v
