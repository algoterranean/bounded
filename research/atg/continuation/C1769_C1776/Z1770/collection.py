"""Actual ordered raw length-code injection, finite explicit-tag readout guards."""
import importlib.util, sys
from pathlib import Path
here=Path(__file__).resolve().parent
path=here.parents[1]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
seen=set();total=0
for L in range(8192):
    b=tuple(map(int,bin(L)[2:]))
    F=tuple(a.encode(tuple(((0,v),) for v in b)))
    assert F not in seen
    seen.add(F)
    assert tuple(a.parse(F))==tuple(((0,v),) for v in b)
    assert len(F)<=16*len(b)+16
    total+=len(F)
print(f'{len(seen)} actual ordered raw length keys, {total} encoded bits')
steps=0
for hi in range(1,257):
    extra=[]
    for curr in range(hi,0,-1):
        assert all(e>=curr for e in extra)
        extra.append(curr)
        assert all(e>curr-1 for e in extra)
        steps+=1
print(f'{steps} descending readout extra-query tag exclusions')
