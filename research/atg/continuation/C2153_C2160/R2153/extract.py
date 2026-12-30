from pathlib import Path
import runpy
here=Path(__file__).resolve().parent
runpy.run_path(str(here.parents[1]/'C2145_C2152/R2145/extract.py'))
runpy.run_path(str(here.parents[1]/'C2033_C2040/D2034/extract.py'))
old=Path('/tmp/R2121-adapter.lean').read_text()
# Keep exact archived evaluator; only prior helper proofs actually used.
old=old[:old.index('namespace R2113')]
r=(here.parents[1]/'C2137_C2144/R2137/Search.lean').read_text()
def cut(s,a,b):return s[s.index(a):s.index(b,s.index(a))]
old+=chr(10).join(['','namespace R2137','open ATG.BinaryPVFormation R2121',cut(r,'theorem sizeHalf','theorem stepExact'),cut(r,'theorem push_tail','theorem scanRec'),cut(r,'theorem sizeBound','theorem certificateSound'),'end R2137',''])
r=(here.parents[1]/'C2145_C2152/R2145/Transport.lean').read_text()
old+=chr(10).join(['namespace R2145','open ATG.BinaryPVFormation R2121',cut(r,'def foldCode','-- Prefix popcount'),'end R2145',''])

d=Path('/tmp/D2034-Object.lean').read_text()
def block(a,b):return d[d.index(a):d.index(b,d.index(a))]
a=block('syntax "!["','def Nat.size')
b=block('namespace ATG.BinaryPVOpenInduction','namespace ATG.BinaryPVDefiningAxioms')
c=block('namespace ATG.BinaryPVNamedPower','namespace D2034')
i=(here.parents[2]/'formalization/BinaryPVIteration.lean').read_text();defs=i[i.index('def stepArgs'):i.index('/-- The bound code')]
c=c.replace("def stepCode",defs+chr(10)+"def stepCode",1)
ds=block('def stepT {n','/-- Actual object derivability')
Path('/tmp/R2153.lean').write_text(old+a+b+c+'''
namespace D2034
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVIteration
'''+ds+'\nend D2034\n'+(here/'Paid.lean').read_text())
