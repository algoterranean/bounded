"""Extract exact historical formed symbols, logical syntax, defining Ax and Derives.
Vector notation via Fin.cases; Nat.size runtime via log2 (same numeric size).
No empty/replaced Ax.
No model theoretic imports/full Mathlib environment available.
"""
from pathlib import Path
base=Path(__file__).resolve().parents[3]/'formalization'
def read(name):return (base/(name+'.lean')).read_text()
def span(s,start,end):return s[s.index(start):s.index(end,s.index(start))]
f=read('BinaryPVFormation');o=read('BinaryPVOpenInduction');a=read('BinaryPVBaseAxioms');d=read('BinaryPVDefiningAxioms');l=read('BinaryPVFOL');p=read('BinaryPVProof');w=read('BinaryPVNamedPower');i=read('BinaryPVIteration');s=read('BinaryPVSelect');g=read('BinaryPVGrammarBits');c=read('BinaryPVCompare')
out=['''import Std
syntax "![" term,* "]" : term
macro_rules
 | `(![]) => `(Fin.elim0)
 | `(![$x]) => `(Fin.cases $x Fin.elim0)
 | `(![$x,$xs,*]) => `(Fin.cases $x ![$xs,*])
''']
def ns(name,opens,body):out.extend([f'namespace ATG.{name}',f'open {opens}' if opens else '',body,f'end ATG.{name}'])
out.append("def Nat.size (n : Nat) : Nat := if n=0 then 0 else n.log2+1")
ns("BinaryPVCut","",span(read("BinaryPVCut"),"def msp (","\ntheorem retained_msp"))
ns('BinaryPVFormation','',span(f,'abbrev Args','\ntheorem capValue_le')+'\n'+span(f,'def recValue','\ntheorem recValue_bound')+'\n'+span(f,'mutual\ninductive Code','\ntheorem push_tail'))
ns('BinaryPVOpenInduction','ATG.BinaryPVFormation',span(o,'inductive OpenFormula','\ndef standardEval'))
ns('BinaryPVBaseAxioms','ATG.BinaryPVFormation ATG.BinaryPVOpenInduction',span(a,'def z {','\ntheorem size_half'))
ns('BinaryPVDefiningAxioms','ATG.BinaryPVFormation ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms',span(d,'def vars','\ntheorem eval_appY')+'\n'+span(d,'def termAxiom','\ntheorem termAxiom_standard'))
ns('BinaryPVFOL','ATG.BinaryPVFormation ATG.BinaryPVOpenInduction',span(l,'inductive Form','\ndef Holds')+'\n'+span(l,'def embedOpen','\ntheorem standard_open')+'\n'+span(l,'def renameTerm','\ntheorem value_rename')+'\n'+span(l,'def weaken','\ntheorem value_weaken'))
ns('BinaryPVProof','ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms',span(p,'abbrev Sub','\ndef envSub')+'\n'+span(p,'def pindBase','\ntheorem context_cons'))
ns('BinaryPVNamedPower','ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms',span(w,'def notCode','\ntheorem not_exact'))
ns('BinaryPVSelect','ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVNamedPower',span(s,'def chooseCode','\ntheorem choose_exact')+'\n'+span(s,'def orT','\ntheorem eqBit_exact')+'\n'+span(s,'def predCode','\ntheorem pred_exact'))
ns('BinaryPVGrammarBits','ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms',span(g,'def lsbCode','\ntheorem lsb_exact')+'\n'+span(g,'def bitCode','\ntheorem bitCode_exact'))
ns('BinaryPVIteration','ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms',span(i,'def stepCode','\ntheorem step_eval')+'\n'+span(i,'def clockAdd','\ntheorem size_half_pow'))
ns('BinaryPVCompare','ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVNamedPower ATG.BinaryPVSelect ATG.BinaryPVIteration ATG.BinaryPVGrammarBits',span(c,'def bitT','\ntheorem eval_vec2'))
body=Path(__file__).with_name('ClockCode.lean').read_text()
out.append(span(body,'namespace D2034','\ndef stepExact')+'\n'+span(body,'/-- Actual object derivability','/-- Standard semantics of the fixed formed clock term')+'\n'+span(body,'-- Parameter order','\n#print axioms degree_code_exact')+'\n#print axioms paid_block_pind_object\n#print axioms instantiate_paid_block'+'\n'+body[body.index('#print axioms paid_bound_sub'):])
out.append(Path(__file__).with_name('Controls.lean').read_text())
Path('/tmp/D2034-Object.lean').write_text('\n'.join(out))
print('actual Code/Term, actual comparison syntax, exact base+notation+PIND Ax and Derives extracted')
