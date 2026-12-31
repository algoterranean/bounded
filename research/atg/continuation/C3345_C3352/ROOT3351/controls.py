from pad_watch import *
from itertools import product
if __name__=='__main__':
    # Legal/invalid raw paths, literal native payload, actual virtual source read.
    fs=[(), N.encode_formula([[(0,True)]]),N.encode_formula([[(2,False)]]),
        N.encode_formula([[]]),(0,), (1,1,1),(0,0,0,0,1,0),TAUT]
    for a in (0,1,2):
        P=PadQuery(source_fixture('scan'),a)
        for F in fs:print('pad',a,len(F),control_pad(P,F,'scan'),flush=True)
        # Small independent actual two-tape parsed payload.
        if a==1:
            e=P.literal();q,rows=N.parse(e,2);assert q==P.q
            p=N.Machine(fs[1],2,q,lambda s,i,w:rows[N.scan_index(s,i,w)]);p.run(10000000)
            assert p.s==q
            print('padparse',q,len(e),hashlib.sha256(bytes(e)).hexdigest(),p.t,flush=True)
    # h=1 deliberately small: source immediate sign (physical sim takes many microsteps)
    # timeout on well-formed and malformed. h=3 pays source short run.
    P=PadQuery(source_fixture('yes'),1)
    for h in (1,3):
        C=PaddedWatchdog(P,h)
        print('watchtable',h,C.q,len(C.dst),C.nbits,C.digest,flush=True)
        for F in ((), (0,), fs[1]):
            q=padded(F,1)
            p=N.Machine(F,2,P.q,P.row);B=(len(F)+26)**h;p.run(B)
            expect=p.s==P.q
            print('watch',h,len(F),expect,control_watch(C,F,expect),flush=True)
