"""D600 paper-derived marked native ground records and finite reference tests.

Not a machine-authenticated universal PV axiom compiler. All native records
remain conditional on authentication of the fixed Z32a Cobham definitions.
"""
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'baseline'/'Track_A'))
from checks import table,read_table,run,cnf,pair,V,W
def const(name):return {'const':name}
def fn(name,*args):return {'fun':name,'args':list(args)}
def rel(name,*args):return {'rel':name,'args':list(args)}
def eq(a,b):return {'eq':[a,b]}
def neg(a):return {'not':a}
def AND(*a):return {'and':list(a)}
def OR(*a):return {'or':list(a)}
def imp(a,b):return {'implies':[a,b]}
def iff(a,b):return {'iff':[a,b]}
zero=const('0');one=fn('S',zero);two=fn('S',one);c=const('c')
T=fn('T598',c);Hi=fn('FirstAppendHi598',c);Lo=fn('FirstAppendLo598',c)
V_c=rel('Valid',c);W_T=rel('Wrun',c,T);S_T=rel('Succ',c,T,fn('Run',c,T))
records=[]
def rec(id,formula,citation,detail,kind='pv_instance'):
    records.append({'id':'D600-'+id,'kind':kind,'formula':formula,
                    'provenance':{'source':'results/D/cycle600.md; results/Z/cycle32.md; results/L/cycle22.md',
                                  'citation':citation,'status':'conditional',
                                  'detail':detail,
                                  'authentication':'paper-derived fixed-native theorem; actual Cobham function IDs/derivation not yet machine authenticated'}})
rec('legal-append',imp(V_c,neg(AND(eq(Hi,one),eq(Lo,one)))),
    'L22 encoding step 2; Z32a native table syntax; R598 FirstAppend bit definitions',
    'Valid table checks all six two-bit fields; legal append codes are 00,01,10 only.')
rec('append-high-fails',imp(AND(V_c,eq(Hi,one)),neg(S_T)),
    'L22 encoding steps 1–3; Z32a Run invariant and Succ; R598 selected unit sign',
    'Initial state/left-sentinel/blank/blank selects first row. Legal hi1 denotes append1 even if halt. T598 negative unit demands exact sole output0. Append-only preserves initial 1; no verified success.')
rec('append-low-fails',imp(AND(V_c,eq(Hi,zero),eq(Lo,one)),neg(S_T)),
    'L22 encoding steps 1–3; Z32a Run invariant and Succ; R598 selected unit sign',
    'Legal 01 denotes append0, T598 positive unit demands exact sole output1. Initial 0 cannot be corrected by subsequent append.')
rec('append-opposition-W',imp(AND(V_c,OR(eq(Hi,one),eq(Lo,one))),W_T),
    'D600 paper lemma; Z32a W_run=Good and not Succ; R598 T598/Bit598 definitions',
    'Both selected unit marked pairs are genuinely Good; hi and lo bits Boolean. Any nonzero legal initial emission is opposite to unique verifying bit. Includes terminal first row; preserves exact 289-clock.')
rec('empty-good',rel('Good',two),'Z32a marked coding: y=2 empty positive pair',
    '2=mark(raw 0), pair delimiter only; empty conjunction has exact empty witness.')
rec('empty-full-trace',rel('Trace',c,two,fn('Run',c,two)),
    'Z32a P_T(e,y,Run(e,y)) by S1_2(PV) bounded induction and Buss conservation',
    'Full Trace arity3; actual empty formula yields inclusive T=4. Ground substitution (c,2).')
rec('empty-W-def',iff(rel('Wrun',c,two),AND(rel('Good',two),neg(rel('Succ',c,two,fn('Run',c,two))))),
    'Z32a definition W_run=G and not D(e,y,Run(e,y))',
    'Actual fixed marked W definition, ground substitution.')
rec('empty-invalid',imp(neg(V_c),neg(rel('Succ',c,two,fn('Run',c,two)))),
    'L22 encoding step3 and Z32a invalid-code rejecting initial configuration',
    'Invalid table starts rejecting, freezes through all four old updates.')
rec('empty-type',neg(rel('Wrun',c,two)),
    'PI203 direct-term type, fixed ordinary unary term t_empty(c)=2',
    'A separate actual negative witness obligation; not an asserted universal PV axiom.',
    kind='type_exclusion')
manifest={'schema':'pv-ground-stage-v1','records':records}
Path(__file__).with_name('d600_native_fragment.json').write_text(json.dumps(manifest,indent=2)+'\n')

# Independent finite reference: exact actual table start-row bits and marked
# candidate. Standard evaluations are not universal PV proofs.
def mark(raw):return (1<<len(raw))+sum((int(b)<<i) for i,b in enumerate(raw))
def unmark(x):return ''.join(str((x>>i)&1) for i in range(x.bit_length()-1)) if x else ''
def hi_lo(e):
    raw=unmark(e);q=raw.find('0')
    assert q>=1 and read_table(raw)
    w=(q+1).bit_length();off=q+1+w+10
    return int(raw[off]),int(raw[off+1])
def choose(e):
    hi,lo=hi_lo(e);F=cnf([[-1 if hi else 1]])
    y=pair(F,'0' if hi else '1');return mark(y),F
assert mark(pair('',''))==2
assert mark(pair(cnf([[1]]),'1'))==7689240575
assert mark(pair(cnf([[-1]]),'0'))==5543854079
# Exhaust first-row native dispositions on q=1, preserving genuine row action
# semantics, including accepting/rejecting final emission on step1.
from itertools import product
cnt=0
for dest,a,b,di,dj,dk,x in product(range(3),repeat=7):
    def row(s,i,aa,bb):
        if (s,i,aa,bb)==(0,0,0,0):return dest,a,b,di,dj,dk,x
        return 1,aa,bb,1,1,1,0
    raw=table(1,row);e=mark(raw);hi,lo=hi_lo(e);y,F=choose(e)
    assert hi*2+lo==x
    assert V(F,unmark(y)[31:])
    if x:assert W(raw,unmark(y))
    cnt+=1

# One genuine standard witness for the finite two-exclusion fragment, not
# all-stage SAT. q2 distinguishes empty input at real right sentinel from
# nonempty, then emits positive unit answer at right wall.
def both_row(s,i,a,b):
    if s==0:
        if i==0:return 0,a,b,2,1,1,0
        if i==3:return 2,a,b,1,1,1,0
        return 1,a,b,2,1,1,0
    if i==3:return 2,a,b,1,1,1,2
    return 1,a,b,2,1,1,0
raw=table(2,both_row);e=mark(raw);y,F=choose(e)
assert hi_lo(e)==(0,0) and not W(raw,'0') and not W(raw,unmark(y))
assert run(raw,'')==(True,'',2) and run(raw,F)==(True,'1',17)
print('D600 native reference:',cnt,'legal first-row cases; both actual type exclusions satisfied by a valid q2 table of raw length',len(raw))
print('Conditional manifest records',len(records),'written to d600_native_fragment.json')
