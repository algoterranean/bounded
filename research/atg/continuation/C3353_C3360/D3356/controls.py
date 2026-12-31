"""Check the fixed literal PA affine block list against exact D3348 grammar."""
from pathlib import Path
import sys,re,random
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parents[1]/'C3345_C3352/D3348'))
from indexed_kernel import names,core_count,IndexedKernel,N,encode_old
s=(P/'CoreBlocks3356.lean').read_text()
s=s.split('def oldBlocks3356')[1].split('def coreBlocks3356')[0]
blocks=[(int(a),int(b))for a,b in re.findall(r'\((\d+),(\d+)\)',s)]
assert len(blocks)==27
checks=0;windows=0
for q in (1,2,3,4,17,257,2**40+1):
    assert [a*q+b for a,b in blocks]==[v for _,v in names(q)]
    assert sum(a*q+b for a,b in blocks*3+[(1,2),(1,2),(0,6),(0,6),(0,2)])==core_count(q)
    checks+=1
for q in (1,2,3):
    E=N.serialize([N.Row((rid%(q+2)),tuple((rid+2*j)%3 for j in range(11))) for rid in range(972*q)],q,5)
    K=IndexedKernel(E)
    for state in range(q):
        for t in range(243):
            # Actual index of choose block and exact source scan row
            # selected by dynamic L/D/R virtual input.
            acc=[];u=t
            for _ in range(5):u,b=divmod(u,3);acc.insert(0,b)
            old=('choose',state,tuple(acc))
            for side,v,a in (('L',2,0),('D',0,1),('D',1,2),('R',2,3)):
                d,act=K.step(('core',side,old),0,0,v)
                rid=(4*state+a)*243+t
                assert d[2][2].rid==rid
                assert d[2][1]==K.rows[rid].dest and tuple(d[2][2])==K.rows[rid].actions
                assert rid<972*q
                windows+=1
print('literal PA old/core block coefficients match exact grammar',checks,'actual choose row extracts',windows)
