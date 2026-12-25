"""Finite control: decorated native rows are legal, unreachable and preserve rejection.

The equality gate is tested with the public-source flag stipulated true. This
is not an implementation of Z227 or a claim that any productive width exists.
"""
from importlib.util import spec_from_file_location, module_from_spec
from pathlib import Path
BASE=Path(__file__).resolve().parents[1]/'baseline'/'Track_A'/'checks.py'
spec=spec_from_file_location('atg_native249',BASE)
m=module_from_spec(spec); spec.loader.exec_module(m)
q=2; r=3; n=1<<r
w=(q+1).bit_length(); row=w+12
def decorate(bits):
    assert len(bits)<=36*(q-1)
    def action(state,i,a,b):
        z=((state-1)*4+i)*9+3*a+b
        emit=int(bits[z]) if state>0 and z<len(bits) else 0
        return (q+1,0,0,1,1,1,emit)
    return m.table(q,action)
def bits(v): return f'{v:0{r}b}'
for u in range(n):
    for v in range(n):
        payload=bits(u)+bits(v)
        code=decorate(payload)
        assert m.read_table(code) is not None
        assert m.run(code,'')==(False,'',1)
        start=q+1
        recovered=''.join(code[start+i*row+row-1] for i in range(36,36+len(payload)))
        assert recovered==payload
        # Equality predicate when an actual public-source flag has passed.
        assert (recovered[:r]==recovered[r:]) == (u==v)
print(f'Z249 native decorated table/equality slice: {n*n} controls, identity rank {n}')
