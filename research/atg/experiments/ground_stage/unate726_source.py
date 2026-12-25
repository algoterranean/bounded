#!/usr/bin/env python3
"""Genuine source-width and actual table-bit menu controls on r0 unate solver."""
from unate726 import build,run_parsed,expected,read_table,cnf,V
from check_stream606 import mark,unmark
from checks import pair
from pathlib import Path
import json
P=Path(__file__).resolve().parent
states,compile_native=build(0);e=compile_native();parsed=read_table(e)
en=mark(e);j=en.bit_length();assert j>len(states)
U=1<<j;P8=1<<(3*j);N=4096*P8;R=(P8-1)//7
F=16+64*(R+37*P8);a=U>>1;p=N-1+2*N*F+2*N*N*(a+U)
raw=cnf([[j]]);ans='0'*(j-1)+'1'
assert p==mark(pair(raw,ans)) and unmark(p)==pair(raw,ans)
ok,got,t=run_parsed(parsed,raw)
assert (ok,got,t)==(True,ans,len(raw)+2*j+3) and V(raw,got)
out=[dict(term='actual Z713 width |c|',marked_code_length=j,raw_formula_length=len(raw),answer_length=j,actual_elapsed=t,deadline=(len(raw)+2)**2)]
raw=cnf([[1]])*j;ok,got,t=run_parsed(parsed,raw)
assert (ok,got,t)==(True,'1',len(raw)+j+4) and V(raw,got)
out.append(dict(term='actual Pstar694(c)',raw_formula_length=len(raw),answer_length=1,actual_elapsed=t,deadline=(len(raw)+2)**2))
for k in (16,64,128,256):
 bits=e[:k//2]+e[-k//2:]
 # additionally a truly nonunit clause from same signs, still unate.
 lits=[i+1 if bit=='1' else -(i+1) for i,bit in enumerate(bits)]
 fs=[[x] for x in lits]+[lits[-3:]]
 raw=cnf(fs);ok,got,t=run_parsed(parsed,raw)
 assert ok and got==bits and V(raw,got) and t==len(raw)+sum(abs(z) for c in fs for z in c)+k+3
 out.append(dict(term='table-bit fragment units+nonunit same-sign clause',answer_length=k,raw_formula_length=len(raw),actual_elapsed=t))
(P/'unate726_source_certificate.json').write_text(json.dumps(out,indent=2)+'\n')
print('R726 source controls:',out)
