"""Historical Q.val controls for genuine residual selector CNFs and bounded menus.
Finite small examples only, not a complexity premise test or full native controller.
"""
from pathlib import Path
from itertools import product
import sys
cont = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
sys.path.insert(0,str(cont/'C1505_C1512/A1510'))
import closure2sat as raw

def encode(C): return bytes(raw.encode(tuple(tuple(cl) for cl in C)))
def mark(w): return bytes(raw.mark(tuple(w)))
def valid(C,w): return Q.val(encode(C),mark(w))
def all_w(C): return product((0,1),repeat=raw.width(C))

def residual(L, mask):
    rows=[j for j in range(len(L)) if not mask[j]]
    if len(rows)==1:
        return L[rows[0]], rows, [0], True
    if not rows:
        return (((0,1),),((0,0),)), rows, [], False
    r=len(rows); offs=[]; n=r
    for j in rows: offs.append(n); n+=raw.width(L[j])
    C=[tuple((k,1) for k in range(r))]
    C.extend(((i,0),(j,0)) for i in range(r) for j in range(i+1,r))
    for s,j in enumerate(rows):
        for cl in L[j]:
            C.append(((s,0),)+tuple((offs[s]+v,b) for v,b in cl))
        # Ensure width even when a block has no occupied highest variable.
        for v in range(raw.width(L[j])):
            C.append(((offs[s]+v,0),(offs[s]+v,1)))
    return tuple(C),rows,offs,False

forms=[(((0,1),),),(((0,0),),),(((0,1),),((0,0),)),(((0,1),(0,0)),), ((),)]
assign_cnt=lift_cnt=proj_cnt=empty_cnt=one_cnt=pack_cnt=0
for L in product(forms,repeat=2):
    for mask in product((False,True),repeat=2):
        C,rows,offs,single=residual(L,mask)
        if not rows: empty_cnt+=1
        if single:
            assert encode(C)==encode(L[rows[0]])
            one_cnt+=1
        expected=any(valid(L[j],w) for j in rows for w in all_w(L[j]))
        observed=False
        for w in all_w(C):
            assign_cnt+=1
            if not valid(C,w): continue
            observed=True
            if single:
                assert valid(L[rows[0]],w)
            else:
                selected=[i for i in range(len(rows)) if w[i]==1]
                assert len(selected)==1
                i=selected[0]; j=rows[i]; off=offs[i]
                assert valid(L[j],w[off:off+raw.width(L[j])])
            proj_cnt+=1
        assert expected==observed
        for s,j in enumerate(rows):
            for a in all_w(L[j]):
                if not valid(L[j],a): continue
                if single: w=a
                else:
                    w=[0]*raw.width(C); w[s]=1
                    w[offs[s]:offs[s]+len(a)]=a
                assert valid(C,w)
                lift_cnt+=1
        if all(not mask[j] or any(valid(L[j],w) for w in all_w(L[j])) for j in range(len(L))) and not observed:
            assert tuple(any(valid(f,w) for w in all_w(f)) for f in L)==mask
            pack_cnt+=1

# Given one finite row menu and fixed additional bounded advice, the first
# successful recipe can be selected without an unbounded search over codes.
menu_controls=0
for n in range(1,9):
    for salt in range(16):
        table=[[(i+j+salt)%5==0 for j in range(n+2)] for i in range(n)]
        first=[next((j for j,v in enumerate(row) if v),None) for row in table]
        assert all((x is not None)==any(row) for row,x in zip(table,first))
        for i,j in enumerate(first):
            if j is not None:
                assert table[i][j] and not any(table[i][:j])
                menu_controls+=1
print('historical residual Val assignments',assign_cnt,'valid lifts',lift_cnt,'valid projections',proj_cnt)
print('empty residual',empty_cnt,'literal singleton residual',one_cnt,'exact pack masks',pack_cnt,'finite menu selections',menu_controls)
