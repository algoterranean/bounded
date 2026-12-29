from pathlib import Path
import runpy
p=Path(__file__).resolve();runpy.run_path(str(p.parents[2]/'C2073_C2080/D2074/extract.py'))
b=Path('/tmp/D2074-Object.lean').read_text(); b=b[:b.index('namespace D2074Controls')]
# New namespace protects the original historical Ax distinction. The only
# additional constructor is ordinary IND for primitive-L OPEN formulas,
# a literal subset of Def 2.1's sharply bounded IND schema.
b=b.replace('ATG.BinaryPVProof','ATG.BinaryPVProofWithIND')
x=b.index('inductive Ax :');
extra='''-- SOURCE-FAITHFUL OPEN IND SUBFRAGMENT (not the full Sigma0b schema).
inductive BaseTerm : {n:Nat}→Term n→Prop where
  | var {n:Nat}(j:Fin n):BaseTerm (.var j)
  | zero {n:Nat}(a:Fin 0→Term n):BaseTerm (.app .zero a)
  | succ {n:Nat}(a:Fin 1→Term n):(∀j,BaseTerm (a j))→BaseTerm (.app .succ a)
  | add {n:Nat}(a:Fin 2→Term n):(∀j,BaseTerm (a j))→BaseTerm (.app .add a)
  | mul {n:Nat}(a:Fin 2→Term n):(∀j,BaseTerm (a j))→BaseTerm (.app .mul a)
  | len {n:Nat}(a:Fin 1→Term n):(∀j,BaseTerm (a j))→BaseTerm (.app .len a)
  | msp {n:Nat}(a:Fin 2→Term n):(∀j,BaseTerm (a j))→BaseTerm (.app .msp a)
  | smash {n:Nat}(a:Fin 2→Term n):(∀j,BaseTerm (a j))→BaseTerm (.app .smash a)
inductive BaseOpen : {n:Nat}→OpenFormula n→Prop where
  | falsum {n:Nat}:BaseOpen (.falsum : OpenFormula n)
  | eq {n:Nat}{a b:Term n}:BaseTerm a→BaseTerm b→BaseOpen (.eq a b)
  | le {n:Nat}{a b:Term n}:BaseTerm a→BaseTerm b→BaseOpen (.le a b)
  | not {n:Nat}{a:OpenFormula n}:BaseOpen a→BaseOpen (.not a)
  | and {n:Nat}{a b:OpenFormula n}:BaseOpen a→BaseOpen b→BaseOpen (.and a b)
  | or {n:Nat}{a b:OpenFormula n}:BaseOpen a→BaseOpen b→BaseOpen (.or a b)
  | imp {n:Nat}{a b:OpenFormula n}:BaseOpen a→BaseOpen b→BaseOpen (.imp a b)
def sindStep {n:Nat}(p:OpenFormula (n+1)):Form (n+1):=
  subst (Fin.cases (succ (.var 0)) (fun j=>.var j.succ)) (embedOpen p)
def sind {n:Nat}(p:OpenFormula (n+1)):Form n:=
  .imp (pindBase p) (.imp (.all (.imp (embedOpen p) (sindStep p))) (.all (embedOpen p)))
'''
b=b[:x]+extra+b[x:]
old='  | induction {n:Nat}(p:OpenFormula (n+1)):Ax (pind p)'
assert b.count(old)==1
new=old+'\n  | successorInduction {n:Nat}(p:OpenFormula (n+1))(hp:BaseOpen p):Ax (sind p)'
b=b.replace(old,new)
f=p.parents[3]/'formalization'
def sl(name,start,end):
    q=(f/name).read_text()
    return q[q.index(start):q.index(end)]
common="\nopen ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms\n"
b+="\nnamespace ATG.BinaryPVBoundedInduction"+common+sl('BinaryPVBoundedInduction.lean','inductive BForm','theorem some_sem')+"\nend ATG.BinaryPVBoundedInduction\n"
b+="\nnamespace ATG.BinaryPVInheritedInduction"+common+"open ATG.BinaryPVBoundedInduction\n"+sl('BinaryPVInheritedInduction.lean','def ordinaryParent','theorem successor_env')+sl('BinaryPVInheritedInduction.lean','def closeAll :','theorem closeAll_true')+"\nend ATG.BinaryPVInheritedInduction\n"
b+="\nnamespace ATG.PaperII.BinaryPrintedAxioms1072"+common+"open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction\n"+sl('PaperIIBinaryPrintedAxioms1072.lean','inductive LTerm','theorem lSharp_sharp')+sl('PaperIIBinaryPrintedAxioms1072.lean','inductive PrintedAx','/-- A finite ordinary first-order derivation') .replace('BinaryPVProof.pind','BinaryPVProofWithIND.pind')+"\nend ATG.PaperII.BinaryPrintedAxioms1072\n"
a=p.with_name('SourceIND.lean').read_text()
Path('/tmp/D2082-SourceIND.lean').write_text(b+'\n'+a+'\n'+p.with_name('Controls.lean').read_text())
print('exact historical object proof replay in a DISTINCT namespace, adding ONLY source Def2.1 primitive-L open successor IND')
