#!/usr/bin/env python3
"""Actual Z713 single-width term and current Pstar source controls on unit718."""
from unit718 import compile_native,run,cnf,V,Q
from check_stream606 import mark,unmark
from checks import pair
import json
from pathlib import Path
P=Path(__file__).resolve().parent
e=compile_native();en=mark(e);j=en.bit_length();assert j>Q
# Standard reference semantics of the actual Z713 formed term, with its
# recurrence R_j=(8^j−1)/7 and exact marker packing. No huge nested eval.
U=1<<j;P8=1<<(3*j);N=4096*P8;R=(P8-1)//7
F=16+64*(R+37*P8);a=U>>1;p=N-1+2*N*F+2*N*N*(a+U)
raw=cnf([[j]]);ans='0'*(j-1)+'1'
assert p==mark(pair(raw,ans)) and unmark(p)==pair(raw,ans)
ok,got,t=run(e,raw)
assert (ok,got,t)==(True,ans,len(raw)+2*j+3) and V(raw,got)
out=[dict(term='actual Z713 width |c|',marked_code_length=j,raw_formula_length=len(raw),answer_length=len(ans),actual_elapsed=t,deadline=(len(raw)+2)**2)]
# Actual Pstar694 repeats positive unit |c| times, answer1.
raw=cnf([[1]])*j;ok,got,t=run(e,raw)
assert (ok,got,t)==(True,'1',len(raw)+j+4) and V(raw,got)
out.append(dict(term='actual Pstar694(c)',raw_formula_length=len(raw),answer_length=1,actual_elapsed=t,deadline=(len(raw)+2)**2))
# Bit-forced finite reference menus from the actual table data at bounded
# widths; the general all-|c| term requires O(|c|^2) raw bits, proven on paper.
for k in (16,64,128,256):
    bits=e[:k//2]+e[-k//2:]
    raw=cnf([[i+1 if bit=='1' else -(i+1)] for i,bit in enumerate(bits)])
    ok,got,t=run(e,raw)
    assert ok and got==bits and V(raw,got) and t==len(raw)+k*(k+1)//2+k+3
    out.append(dict(term='actual table-bit fragment forced units',answer_length=k,raw_formula_length=len(raw),actual_elapsed=t))
(P/'unit718_source_certificate.json').write_text(json.dumps(out,indent=2)+'\n')
print('R718 genuine Z713 width and source portfolios:',out)
