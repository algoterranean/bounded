"""Actual selected source finish and arrival rows on historical literal
Rect code. Prepared matching last-source macro state, not full
arbitrary-model induction. Direct source history confirms actual sign."""
from pathlib import Path
from itertools import product
from functools import lru_cache
import sys
R=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(R/'C3345_C3352/A3345'),str(R/'C3345_C3352/D3348')]
from rect import Rect,N
import indexed_kernel as I
cases=direct=moved=source_records=steps=old_bits=query_bits=0
for q,sg,mv in product((1,2,3),range(2),range(3)):
    def row(s,a,w):
        return N.Row(q+sg,tuple(w)+(mv,)+(1,)*5)
    E=N.serialize([row(s,a,w) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);T=Rect(K,I);decoder=lru_cache(None)(T.decode_literal)
    sign=I.SIGNS[sg]
    for raw in [(),(0,),(1,0),(0,1,1),(1,1,0,1)]:
        left=5;F=(1,0,1);out=[1,0,0];scratch={0:2,4:1,7:1,10:1,13:1,16:1,31:2}
        query={0:2,left:2,left+len(raw)+1:2,**{left+1+i:1 for i,b in enumerate(raw)if b}}
        for h in range(len(raw)+2):
            a=N.read_input(raw,h);side='L' if h==0 else 'R' if h==len(raw)+1 else 'D'
            # A genuine source row 0 with virtual input at h and all
            # zero work reads. This is an actual last transition of
            # the finite table; source initialization is not inferred
            # for arbitrary prepared h.
            src=N.Machine(raw,5,q,row);src.h=h;src.step();assert src.s==q+sg
            hp=src.h;side2='L'if hp==0 else 'R'if hp==len(raw)+1 else 'D'
            rid=N.scan_index(0,a,(0,)*5)
            decoded=K.rows[rid];assert decoded.dest==q+sg and decoded.actions[5]==mv
            act=I.RowActions(decoded.actions,rid)
            M=N.Machine(F,2,T.q,decoder)
            M.s=T.encode(('call',('core',side,('finish',decoded.dest,act))))
            M.h=len(F)+1;M.head=[0,left+h];M.out=out[:];M.tapes=[dict(scratch),dict(query)]
            M.step()
            moving=(hp!=h)
            if moving:
                assert M.s==T.encode(('call',('arrive',mv,sign))) and M.head==[0,left+hp]
                M.step();moved+=1
            else:direct+=1
            assert M.s==T.encode(('call',('clear_find',side2,sign)))
            assert M.head==[1,left+hp] and M.h==len(F)+1 and M.out==out
            assert {i:x for i,x in M.tapes[0].items()if x}==scratch
            assert {i:x for i,x in M.tapes[1].items()if x}==query
            assert M.t==1+moving
            cases+=1;steps+=M.t;old_bits+=len(out);query_bits+=len(raw);source_records+=1
print("actual selected terminal rows",cases,"direct/clamped",direct,"moving arrivals",moved,
      "prepared source last transitions",source_records,"physical steps",steps,
      "old output bits",old_bits,"raw query bits",query_bits)

# Independent full original source first Records from initial state0,
# and actual W_e source-core execution from its genuine call-entry
# scratch/query frame. No prepared finish state in this section.
full=full_src_steps=full_steps=last_frames=clean_frames=raw_checks=0
for q,sg,mv in product((1,2,3),range(2),range(3)):
    def row(s,a,w):
        return N.Row(s+1 if s+1<q else q+sg,tuple(w)+(mv,)+(1,)*5)
    E=N.serialize([row(s,a,w) for s,a,w in product(range(q),range(4),product(range(3),repeat=5))],q,5)
    K=I.IndexedKernel(E);T=Rect(K,I);decoder=lru_cache(None)(T.decode_literal)
    sign=I.SIGNS[sg]
    raw=(1,0,1,1);left=5;F=(0,1);out=[1,0]
    src=N.Machine(raw,5,q,row)
    src_prev=None
    # Physically valid first source record: initial blank work tapes,
    # actual source state sequence 0..q-1 (no earlier terminal), then sign.
    while src.s<q:
        src_prev=(src.s,src.h,tuple(t.get(h,0) for t,h in zip(src.tapes,src.head)))
        src.step()
    assert src.s==q+sg and src.t==q
    ps,ph,pw=src_prev
    rid=N.scan_index(ps,N.read_input(raw,ph),pw)
    decoded=K.rows[rid];assert decoded.dest==q+sg and decoded.actions[5]==mv
    query={0:2,left:2,left+len(raw)+1:2,**{left+1+i:1 for i,b in enumerate(raw)if b}}
    M=N.Machine(F,2,T.q,decoder)
    M.s=67; M.h=len(F)+1;M.head=[0,left]; M.out=out[:];M.tapes=[{},dict(query)]
    prev_seen=False
    while M.s not in (13,24):
        z=T.decode(M.s)
        if z[0]=='call':
            x=z[1]
            if x[0]=='core' and x[2][0]=='finish':
                d,ac=x[2][1:]
                if d==q+sg:
                    assert ac.rid==rid and M.head==[0,left+ph] and M.out==out
                    prev_seen=True;last_frames+=1
            if x[0]=='clear_find' and M.head[0]==1:
                expect_side='L' if src.h==0 else 'R'if src.h==len(raw)+1 else 'D'
                assert prev_seen and x[1:]==(expect_side,sign)
                assert M.head[1]==left+src.h
                # Actual entire grown scratch grid still represents
                # source final work symbols and heads before cleanup.
                cols=q+1
                assert M.tapes[0][0]==2 and M.tapes[0][15*cols+1]==2
                for col in range(cols):
                    for j in range(5):
                        sym=src.tapes[j].get(col,0)
                        at=1+15*col+3*j
                        assert [M.tapes[0].get(at+k,0)for k in range(3)]==[sym//2,sym%2,int(src.head[j]==col)]
                        raw_checks+=3
                clean_frames+=1
        M.step()
        assert M.t<100_000 and tuple(M.out[:len(out)])==tuple(out)
    assert prev_seen and M.s==(13 if sg==0 else 24) and M.head==[0,left]
    assert not any(M.tapes[0].values())
    assert M.out==(out+[0] if sg==0 else out)
    assert {i:x for i,x in M.tapes[1].items()if x}==query
    full+=1;full_src_steps+=src.t;full_steps+=M.t
print("full actual source-core calls",full,"source first steps",full_src_steps,
      "last finish matches",last_frames,"signed cleanup entries",clean_frames,
      "source final scratch checks",raw_checks,"physical elapsed",full_steps)
