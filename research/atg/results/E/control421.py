"""Small actual native control for E421 reverse compiler.
Toy f(x)=NOT x is not cryptographically hard. Two explicit inverter schedules
(negation and identity) read output unit's sign, compute candidate preimage and
complete f-circuit assignment, emit it, and accept under native clock.
"""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "baseline" / "Track_A"))
from checks import cnf, parse, V, table, read_table, run

base = cnf([(-2,-1),(2,1)])  # variable 2 = NOT variable 1
sign_pos = len(base)+3+2+1   # raw last bit of unit sign token; physical +1
# States are labels with an action callback returning (dest,a_write,b_write,di,dj,dk,emit).
# Compile both a correct inverter gate (NOT) and wrong inverter gate (identity).
def compile_native(negate):
    names = [("movein",i) for i in range(sign_pos)] + [
        ("capture",), ("back",), ("read_y",), ("write_x",0), ("write_x",1),
        ("read_x",), ("write_f",0), ("write_f",1), ("emit_x",), ("emit_f",)]
    idx={name:i for i,name in enumerate(names)}
    q=512  # fixed unreachable padding; larger than actual finite controller
    assert len(names)<q
    def tr(s,i,a,b):
        def out(dst, aw=a, di=1,dj=1,emit=0):
            return (idx[dst] if isinstance(dst,tuple) else dst, aw,b,di,dj,1,emit)
        if s>=len(names): return out(q+1)
        name=names[s]; kind=name[0]
        if kind=="movein":
            k=name[1]
            return out(("movein",k+1) if k+1<sign_pos else ("capture",),di=2)
        if kind=="capture":
            if i not in (1,2):return out(q+1)
            return out(("back",),aw=3-i,dj=2)  # sign last raw bit complement
        if kind=="back":return out(("read_y",),dj=0)
        if kind=="read_y":
            if a not in (1,2):return out(q+1)
            y=a-1;x=(1-y) if negate else y
            return out(("write_x",x),dj=2)
        if kind=="write_x":return out(("read_x",),aw=1+name[1])
        if kind=="read_x":
            if a not in (1,2):return out(q+1)
            return out(("write_f",2-a),dj=2)
        if kind=="write_f":return out(("emit_x",),aw=1+name[1],dj=0)
        if kind=="emit_x":return out(("emit_f",),dj=2,emit=a)
        if kind=="emit_f":return out(q,emit=a)
        raise AssertionError(name)
    return table(q,tr)

cases=0
for negate in (False,True):
    e=compile_native(negate)
    assert read_table(e)[0]==512
    for y in (0,1):
        times=[]
        for pad in (0,1,7,32):
            # output unit signs determine target y. Tautology padding irrelevant.
            F=base+cnf([(2 if y else -2,)])+cnf([(1,-1)]*pad)
            assert parse(F)[1]==2
            ok,ans,t=run(e,F)
            assert ok and len(ans)==2 and t<=(len(F)+2)**2
            x=(1-y) if negate else y
            assert ans==str(x)+str(1-x)
            assert V(F,ans)==negate
            times.append(t);cases+=1
        assert len(set(times))==1 # actual active runtime independent of tail pad
print(f"E421 native compiler control passed: {cases} exact runs; active runtime independent of trailing padding")
