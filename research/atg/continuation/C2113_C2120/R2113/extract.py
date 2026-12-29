from pathlib import Path
here=Path(__file__).resolve().parent
base=here.parents[2]/'formalization'
s=(base/'BinaryPVFormation.lean').read_text()
block=s[s.index('abbrev Args'):s.index('theorem push_tail')]
body=(here/'Support.lean').read_text()
out=Path('/tmp/R2113-support.lean')
out.write_text('''import Std
namespace Nat
def size (n : Nat) : Nat := if n=0 then 0 else n.log2+1
end Nat
namespace ATG.BinaryPVCut
def msp (x k : Nat) : Nat := x.shiftRight k
def smash (x y : Nat) : Nat := 2^(x.size*y.size)
end ATG.BinaryPVCut
namespace ATG.BinaryPVFormation
'''+block+'''
end ATG.BinaryPVFormation
'''+body)
p2=(base/'PaperII.lean').read_text()
cp=(base/'PaperIIConePack.lean').read_text()
strip=p2[p2.index('def stripMarker'):p2.index('def verify (w a',p2.index('def stripMarker'))]
pair=p2[p2.index('def pairEncode'):p2.index('theorem readPair_sound',p2.index('def pairEncode'))]
codec=cp[cp.index('def encode'):cp.index('theorem readFuel_sound')]
body2=(here/'Codec.lean').read_text()
Path('/tmp/R2113-codec.lean').write_text('import Std\nnamespace R2113Codec\nabbrev Word := List Bool\n'+strip+pair+codec+body2)
print('Exact archived Args/Code/Term/capValue/recValue/evalCode/evalTerm; Std numeric adapter')
