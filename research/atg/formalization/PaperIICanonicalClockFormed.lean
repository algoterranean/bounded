import PaperIISourceRecRemaining
import PaperIICanonicalRecordsReduced1062
/-! An actual finite CN formation code for the capped power recursor
used in the original native clock certificate. At every index it
produces a canonical all-true unary string of length capped b tau i.
No full power is computed. This identifies the precise same existing
bounded-recursion programming obligation, not a new clock hypothesis. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 2000
namespace ATG.PaperII.CanonicalClockFormed
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
open ATG.GrammarVPVLanguage ATG.GrammarVPVBase ATG.GrammarVPVAxiomSchemas
open ATG.GrammarVPVFormation ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section
open Classical

abbrev Arg : Fin 2→Ty := fun _=>Ty.num
abbrev Step := StepCtx Arg
abbrev Q := prepend Step

def oneC {k:Nat}{ctx:Fin k→Ty} : CTerm k ctx .num := .app .one Fin.elim0
def addC {k:Nat}{ctx:Fin k→Ty}(x y:CTerm k ctx .num):CTerm k ctx .num:=.app .plus ![x,y]
def mulC {k:Nat}{ctx:Fin k→Ty}(x y:CTerm k ctx .num):CTerm k ctx .num:=.app .times ![x,y]
def lenC {k:Nat}{ctx:Fin k→Ty}(x:CTerm k ctx .str):CTerm k ctx .num:=.app .len ![x]

def g : Code 2 Arg .str := .comp (.impl .falsum .falsum) .one
def pStep : CMatrix 5 Q := .le (addC (.var 0) oneC) (mulC (.var 3) (lenC (.var 1)))
def h : Code 4 Step .str := .comp pStep (.sizeVar 3)
def bound : Base (prepend Arg) := .sizeVar 2
def clockCode : Code 3 (prepend Arg) .str := .recursion g h bound

def arg (b τ:Nat) : Env Arg := ![b,τ]

theorem unaryCanon (n:Nat):Canon (List.replicate n true):=by
  cases n with
  | zero=>exact Or.inl rfl
  | succ n=>right;simp [List.getLast?_replicate]

theorem rawBit_unary (j n:Nat):rawBit j (List.replicate n true) ↔ j<n:=by
  by_cases hj:j<n
  · have hh:j<(List.replicate n true).length:=by simpa using hj
    simp [rawBit,List.getElem?_eq_getElem hh,hj]
  · have hh:(List.replicate n true).length≤j:=by simp;omega
    simp [rawBit,List.getElem?_eq_none hh,hj]

theorem bits_unary (a b:Nat) : (bits a (fun i=>i<b)).val=List.replicate (min a b) true:=by
  apply canon_ext (bits a _).property (unaryCanon _)
  intro i
  rw [bits_spec,rawBit_unary,Nat.lt_min]
theorem base_exact (b τ:Nat):((realizeCode g).run (arg b τ)).val=[true]:=by
  change (bits 1 (fun _=>False→False)).val=[true]
  apply canon_ext (bits 1 _).property (unaryCanon 1)
  intro i
  rw [bits_spec]
  change (i<1 ∧ (False→False)) ↔ rawBit i (List.replicate 1 true)
  rw [rawBit_unary]
  tauto

theorem step_exact (b τ j:Nat) (z:Str):
    ((callH (realizeCode h) j (arg b τ) z).val)=List.replicate (min τ (b*z.val.length)) true :=by
  let x:=extendSort .str z (extend j (arg b τ))
  have hb:∀ i, predicate (realizeMatrix pStep) i x ↔ i<b*z.val.length :=by
    intro i
    unfold predicate pStep realizeMatrix
    rw [eval_le]
    change i+1≤b*z.val.length ↔ _
    omega
  change (bits τ (fun i=>predicate (realizeMatrix pStep) i x)).val=_
  have he:(fun i=>predicate (realizeMatrix pStep) i x)=(fun i=>i<b*z.val.length):=funext (fun i=>propext (hb i))
  rw [he,bits_unary]

theorem cap_exact (b τ j:Nat):(bound.op.run (extend j (arg b τ)))=τ:=rfl

theorem clockCode_exact (b τ j:Nat):
    ((realizeCode clockCode).run (extend j (arg b τ))).val=List.replicate (PaperI.capped b τ j) true:=by
  induction j with
  | zero=>exact base_exact b τ
  | succ j ih=>
    change (truncate (callH (realizeCode h) j (arg b τ)
      ((realizeCode clockCode).run (extend j (arg b τ)))) (bound.op.run (extend j (arg b τ)))).val=_
    change trim ((callH (realizeCode h) j (arg b τ) ((realizeCode clockCode).run (extend j (arg b τ)))).val.take (bound.op.run (extend j (arg b τ))))=_
    rw [step_exact,ih,List.length_replicate,cap_exact,PaperI.capped]
    have hh:min τ (b*PaperI.capped b τ j)≤τ:=Nat.min_le_left _ _
    rw [List.take_of_length_le (by simpa using hh),trim_of_canon _ (unaryCanon _)]

#print axioms unaryCanon
#print axioms bits_unary
#print axioms base_exact
#print axioms step_exact
#print axioms cap_exact
#print axioms clockCode_exact
end
end ATG.PaperII.CanonicalClockFormed
