from delay import *
from itertools import product
packets=bits=cross=0
for n in (1,2,3):
    for x in product((0,1),repeat=n):
        y=toy(x);E,ep,u=make(n,y)
        assert decode(E)==(n,y)
        F,w=initial(E)
        assert not Q.val(F,w)
        z,t=phys(E,ep,u,F);assert t==3*(2**n-1)
        assert len(z)>=2**n and Q.qcheck(E,u,F,w,z,ep)
        assert late(E,z[:2**n-1])[1]==bytearray()
        F2,w2,c=late(E,z)
        assert F2==F and Q.val(F,w2) and not Q.qcheck(E,u,F,w2,z,ep)
        assert tuple(Q.unmark(w2)[:n])==x
        for w0 in product((0,1),repeat=2*n):
            assert Q.val(F,Q.mark(w0))==(tuple(w0[n:])==y and toy(w0[:n])==y)
            cross+=1
        packets+=1;bits+=len(z)
    print('actual native delay width',n,'elapsed',t,'packet bitlength',len(z),'compact E/F/u bits',len(E),len(F),len(u))
# A public one-bit threshold of actual packet length suffices for abstract
# semantic information, though brute-force procedure uses its fuel.
n=4;y=(1,0,0,1); E,ep,u=make(n,y);F,_=initial(E)
_,t=phys(E,ep,u,F,False);assert t>=2**n
print('higher-width native terminal-only clock',n,t)
print('actual complete late-upgrade NO packets',packets,'packets bits',bits,'exact raw toy preimage crossed Val',cross)
