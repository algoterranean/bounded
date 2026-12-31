"""Actual native two-work search rows, output fields, and Val readback."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def pack_search(q,F,T,hist):
    # Literal PaperI.Native encodeWire, wireCodec and packTrace layout.
    out=bytearray()
    b=N.width(q)
    for i in range(q+2):out.extend(Q.be(i,b))
    for s,h,H,C,O in hist:
        out.extend(Q.hot(q+2,s));out.extend(Q.hot(len(F)+2,h))
        for j in H:out.extend(Q.hot(T+1,j))
        for tape in C:
            for k in range(T+1):out.extend(Q.be(tape.get(k,0),2))
        out.extend(Q.hot(T+1,len(O)))
        out.extend(O);out.extend((0,)*(T+1-len(O)))
    out.append(1)
    return out

def snap(M):return M.s,M.h,tuple(M.head),tuple(dict(t) for t in M.tapes),tuple(M.out)

def native_rows(F,acts):
    q=len(acts);rows=[]
    for s,act in enumerate(acts):
        # Physical historical six action fields; output actual trit.
        rows.extend([N.Row(s+1,(0,0,1,1,1,act))]*36)
    E=N.serialize(rows,q,2);decoded=N.parse(E,2);assert decoded is not None
    M=N.Machine(F,2,q,lambda s,a,w:decoded[1][N.scan_index(s,a,w)])
    hist=[snap(M)]
    for _ in acts:M.step();hist.append(snap(M))
    assert M.s==q
    return q,hist,pack_search(q,F,q,hist)

packets=rowschecked=preserved=emits=silent=0
for q in range(1,5):
    for acts in product((0,1,2),repeat=q):
        F=N.encode_formula([[(0,1),(1,0)]])
        qq,hist,W=native_rows(F,acts)
        assert qq==q
        T=q;n=len(F);b=N.width(q)
        outbase=q+2+n+2+2*(T+1)+4*(T+1)
        rowwidth=outbase+2*(T+1);rank=(q+2)*b
        assert len(W)==rank+(T+1)*rowwidth+1
        actual=[]
        for i,(_,_,_,_,expected) in enumerate(hist):
            base=rank+i*rowwidth+outbase
            L=Q.unhot(W[base:base+T+1])
            assert L==len(expected)<=i
            bits=tuple(W[base+T+1:base+2*(T+1)])
            assert bits[:L]==expected and not any(bits[L:])
            actual.append(bits[:L]);rowschecked+=1
        assert not actual[0]
        for i,act in enumerate(acts):
            assert actual[i+1][:len(actual[i])]==actual[i];preserved+=1
            if act==0:
                assert actual[i+1]==actual[i];silent+=1
            else:
                assert actual[i+1]==actual[i]+(act==2,);emits+=1
        packets+=1
# Actual full-width output readback: test trailing false retained by
# separately marked historical assignment, not numerical trim.
F=N.encode_formula([[(0,1)],[(1,0)]])
for a in product((0,1),repeat=2):
    q,H,W=native_rows(F,tuple(1+x for x in a))
    assert H[-1][-1]==a
    assert N.raw_verify(F,a)==(a==(1,0))
print('actual packed search packets/rows',packets,rowschecked,'exact chronological prefix preservation',preserved,
      'output trit emits/silent',emits,silent,'actual complete Val payload tests',4)
