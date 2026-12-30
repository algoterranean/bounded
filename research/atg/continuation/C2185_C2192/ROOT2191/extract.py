"""Reconstruct only unchanged historical constructors/eager evaluator, plus numerical slice proofs."""
from pathlib import Path
import runpy
here=Path(__file__).resolve().parent
cont=here.parents[1]
runpy.run_path(str(cont/'C2137_C2144/D2138/extract.py'))
old=Path('/tmp/D2138-Object.lean').read_text()
front=old.split('namespace ATG.G2036',1)
prefix=front[0]
block='namespace ATG.G2036'+front[1].split('end ATG.G2036',1)[0]+'end ATG.G2036\n'
start=old.index('mutual\npartial def eagerCode')
stop=old.index('\nend\n#eval',start)+len('\nend\n')
eager='namespace D2138Controls\nopen ATG.BinaryPVFormation ATG.BinaryPVCut\n'+old[start:stop]+'end D2138Controls\n'
base=prefix+'\n'+block+'\n'+eager
Path('/tmp/ROOT2191ParserBase.lean').write_text(base)
base+='\nnamespace ATG.BinaryPVFormation\ntheorem capValue_eq {a b:Nat} (h:a≤b) : capValue a b = a := if_pos h\nend ATG.BinaryPVFormation\n'
p=cont/'C2033_C2040/G2036/Correctness.lean'
base+='\n'+'\n'.join(x for x in p.read_text().splitlines() if not x.startswith(('import ','#print axioms')))+'\n'
p=cont/'C2041_C2048/G2044/Uniform.lean'
base+='\n'+'\n'.join(x for x in p.read_text().split('theorem B_bit',1)[0].splitlines() if not x.startswith(('import ','#print axioms')))+'\nend\nend ATG.G2044\n'
p=cont/'C2041_C2048/G2044/Adapter.lean'
base+='\n'+'\n'.join(x for x in p.read_text().splitlines() if not x.startswith(('import ','#print axioms'))).replace('msp:=Nat.shiftRight_eq_div_pow','msp:=by intros; rfl')+'\n'
Path('/tmp/ROOT2191SemBase.lean').write_text(base)
print('exact parser source/evaluator and numerical slice adapter extracted')
