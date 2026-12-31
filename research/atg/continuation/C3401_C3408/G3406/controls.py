"""Finite exhaustive affine-hash isolation on actual historical raw Val and Q.
Not an implementation of a PRG or an E=NE decider.
"""
import itertools,sys,importlib.util
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2001_C2008/G2004/packed_q.py'
s=importlib.util.spec_from_file_location('pq3406',p);Q=importlib.util.module_from_spec(s);sys.modules[s.name]=Q;s.loader.exec_module(Q)
N=Q.N
E=N.serialize([N.Row(1,(0,)*5+(1,)*6)]*N.SCAN_D,1,5);pa=N.parse(E,5)
forms=val=hashes=unique=qcheck=bitcalls=0
for n in range(1,4):
    U=list(itertools.product(range(2),repeat=n))
    masks=list(range(1,1<<len(U))) if n<3 else [1,3,7,15,31,63,127,255,85,170,97]
    rows=[sum(1<<j for j,w in enumerate(U) if (sum(w[i]*((r>>i)&1) for i in range(n))+((r>>n)&1))%2==0)
          for r in range(1<<(n+1))]
    for S in masks:
        C=[[(i,not bool(x[i])) for i in range(n)] for j,x in enumerate(U) if not (S>>j)&1]
        C += [[(i,True),(i,False)] for i in range(n)] # exact width
        F=N.encode_formula(C)
        V=0
        for j,w in enumerate(U):
            if N.raw_verify(F,w): V|=1<<j
            val+=1
        assert V==S
        M=V.bit_count();k=(M-1).bit_length()+1;den=2**k
        assert 2*M<=den<4*M
        Nseed=one=many=moment=pairmoment=0;first=None
        for hs in itertools.product(rows,repeat=k):
            H=V
            for row in hs: H&=row
            z=H.bit_count();Nseed+=1;one+=z>=1;many+=z>=2
            moment+=z;pairmoment+=z*(z-1)
            if z==1 and first is None: first=H
        assert moment*den==Nseed*M
        assert pairmoment*den**2==Nseed*M*(M-1)
        assert one-many>=moment-pairmoment
        assert 8*(one-many)>=Nseed and first
        hashes+=Nseed;unique+=one-many
        w=tuple(int(any((first>>j)&1 and x[i] for j,x in enumerate(U))) for i in range(n));bitcalls+=n
        assert N.raw_verify(F,w)
        mach=N.Machine(F,5,1,lambda z,a,w:pa[1][N.scan_index(z,a,w)])
        h=[Q.snap(mach)];mach.step();h.append(Q.snap(mach))
        rec=Q.build(E,F,h,2,w)
        assert Q.check_q(E,Q.mark(F),Q.mark((1,1)),Q.mark(()),rec,pa)
        qcheck+=1;forms+=1
print('actual formula families',forms,'native Val checks',val,'complete affine hash trials',hashes,'unique fibers',unique,'coherent bit queries',bitcalls,'actual Q',qcheck)
