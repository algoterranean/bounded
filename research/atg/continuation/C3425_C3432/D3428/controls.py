"""Actual native search outputs, first-terminal readback and signed raw Val."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def frame(m,q,F,T):
    Z=T+1
    r=list(Q.hot(q+2,m.s))+list(Q.hot(len(F)+2,m.h))
    for j in m.head:r.extend(Q.hot(Z,j))
    for c in m.tapes:
        for p in range(Z):r.extend(Q.be(c.get(p,0),2))
    r.extend(Q.hot(Z,len(m.out)));r.extend(m.out);r.extend([0]*(Z-len(m.out)))
    return r
def decode_output(r,q,F,T):
    Z=T+1;base=q+2+len(F)+2+6*Z
    length=Q.unhot(r[base:base+Z])
    assert length<=T and not any(r[base+Z+length:base+2*Z])
    bits=tuple(r[base+Z:base+Z+length]);v=2**length+sum(x<<i for i,x in enumerate(bits))
    assert v.bit_length()==length+1
    return length,bits,v
forms=[[],[[]],[[(0,1)]],[[(0,1)],[(1,0)]],[[(0,0),(1,1)],[(2,0)]],[[(0,1)],[(0,0)]]]
checks=clips=payloadbits=accepted=badyes=nos=wrong_word_rejects=trailing=0
for formula in forms:
    F=N.encode_formula(formula)
    for length in range(4):
        for value in product((0,1),repeat=length):
            for sign in (False,True):
                q=length+1;T=q+4
                acts=[1+x for x in value]+[0]
                rows=[]
                for s,act in enumerate(acts):
                    dest=s+1 if s+1<q else (q if sign else q+1)
                    rows += [N.Row(dest,(0,0,1,1,1,act))]*36
                E=N.serialize(rows,q,2);dec=N.parse(E,2);assert dec is not None
                read=lambda s,a,w:dec[1][N.scan_index(s,a,w)]
                m=N.Machine(F,2,q,read)
                for j in range(q):assert m.s<q;m.step()
                assert m.s==(q if sign else q+1)
                short=decode_output(frame(m,q,F,q),q,F,q)
                for j in range(q,T):m.step()
                padded=decode_output(frame(m,q,F,T),q,F,T)
                assert short==padded and short[1]==value and short[0]==length
                valid=bool(N.raw_verify(F,value))
                receipt=sign and padded[1]==value and valid
                assert receipt==(sign and valid)
                # A substitute marked word is never the verified output,
                # even if the substitute passes original Val.
                for candidate in product((0,1),repeat=length):
                    if candidate!=value and N.raw_verify(F,candidate):
                        assert not (candidate==padded[1] and sign and N.raw_verify(F,candidate))
                        wrong_word_rejects+=1
                accepted+=receipt;badyes+=sign and not valid;nos+=not sign
                trailing+=bool(length and not value[-1]);checks+=1;clips+=1;payloadbits+=length
assert accepted and badyes and nos and wrong_word_rejects
print('actual native first records',checks,'padded/short readbacks',clips,'payload bits',payloadbits,
      'signed verified',accepted,'YES invalid rejected',badyes,'NO rejected',nos,
      'different genuine Val word substitutions rejected',wrong_word_rejects,'trailing zero preserved',trailing)
