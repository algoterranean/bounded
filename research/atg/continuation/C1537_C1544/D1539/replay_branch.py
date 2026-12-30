"""Finite genuine source replay across physical classifier variants.
Reuse original prefix-DFA and verifier, not a new native compiler."""
from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1529_C1536"/"A1534"/"controls.py"
spec=importlib.util.spec_from_file_location("envelope_fixture1534",P)
A=importlib.util.module_from_spec(spec);sys.modules[spec.name]=A;spec.loader.exec_module(A)
mark=A.mark;unmark=A.unmark;encode=A.encode;verify=A.verify
# Native tag adds variable0; core original variable0 becomes x1.
# Stage0 selected logical bit a preserved across every variant.
# Stage1 logical bit condition encoded with variant-specific physical bit.
def stage0(mask):
    return A.tag(0,encode((((0,0),(0,1)),)+tuple((((0,b),(0,1-b))) for b in mask)))
def stage1(mask,a,t):
    # Reads code flag and actual prior native terminal clock.
    # All future-mask changes here only alter bit-renaming and padding.
    noise=tuple(((0,b),(0,1-b)) for b in (*mask,t%2))
    return A.tag(1,encode(((((0,mask[1]),),) if a==0 else ((),))+noise))
def allw(F):
    return tuple(mark(w) for w in product((0,1),repeat=2) if verify(F,mark(w)))
def stage0_w(a):return mark((0,a))
def stage1_transport(w,frommask,tomask):
    assert unmark(w)[1]==frommask[1]
    return mark((unmark(w)[0],tomask[1]))
variants=list(product((0,1),repeat=2))
native={m:A.make_dfa(m)[1] for m in variants}
n0=n1=trans=0
classes=[set(),set()]
for mask in variants:
    F=stage0(mask);yes,t=native[mask](F);assert yes==bool(mask[0]);n0+=1
    for a in (0,1):
        assert verify(F,stage0_w(a))
        G=stage1(mask,a,t);v,_=native[mask](G);assert v==bool(mask[1]);n1+=1
        assert bool(allw(G))==(a==0)
        classes[a].add(G)
        if a==0:
            for other in variants:
                _,tt=native[other](stage0(other));GG=stage1(other,a,tt)
                for w in allw(G):
                    assert verify(GG,stage1_transport(w,mask,other));trans+=1
        else:assert not allw(G)
# Choose stage0 bit by prototype, teacher logical bit a; then stage1 bit
# from prototype under chosen earlier branch; final code only mask.
completed=[]
for a in (0,1):
    prototype=(1,0);_,t=native[prototype](stage0(prototype))
    bit=bool(allw(stage1(prototype,a,t)));mask=(1,int(bit))
    F=stage0(mask);v,t=native[mask](F);assert v and verify(F,stage0_w(a))
    G=stage1(mask,a,t);v,_=native[mask](G);assert v==bit
    if bit:
        wp=allw(stage1(prototype,a,native[prototype](stage0(prototype))[1]))[0]
        assert verify(G,stage1_transport(wp,prototype,mask))
    else:assert not allw(G)
    completed.append(mask)
assert completed==[(1,1),(1,0)]
# Both truthful previous witnesses reachable under same earlier YES: global
# existential lower positive but no universal upper possible for class1.
assert classes[0] and classes[1]
# Diagonal family changes degree on current bit, defeating both variants.
diag=[]
for bit in (0,1):
    mask=(1,bit);G=A.tag(1,encode(((),) if bit else ((((0,0),(0,1)),))))
    v,_=native[mask](G);actual=bool(allw(G))
    assert v!=actual;diag.append((bit,v,actual))
print(dict(native_stage0=n0,native_stage1=n1,witness_transfers=trans,chosen_final_masks=completed,diagonal=diag,positive_class_keys=len(classes[0]),negative_class_keys=len(classes[1])))
