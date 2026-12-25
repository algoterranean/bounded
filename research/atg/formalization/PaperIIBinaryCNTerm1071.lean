import PaperIIBinaryCNCompare1071
import GrammarVPVCodedSubstitution

namespace ATG.PaperII.BinaryCNTerm1071
open ATG.PaperII.BinaryCNShift1071 ATG.PaperII.BinaryCNCompare1071
open ATG.BinaryPVCut ATG.BinaryPVGrammarBits
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVFormation
open ATG.GrammarVPVFormedPower ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas
open ATG.GrammarVPVCodedSubstitution ATG.GrammarVPVBase
open ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 1500000

def bsum {n k:Nat}{ctx:Fin k→Ty}(f:Fin n→Base ctx):Base ctx :=
  (List.ofFn f).foldr Base.add .zero

def bpow {k:Nat}{ctx:Fin k→Ty}(b:Base ctx):Nat→Base ctx
  | 0=>.one
  | n+1=>.mul (bpow b n) b

theorem bsum_run {n k:Nat}{ctx:Fin k→Ty}(f:Fin n→Base ctx)(x:Env ctx) :
    (bsum f).op.run x=∑ i,(f i).op.run x := by
  have h : ∀ l:List (Base ctx),(l.foldr Base.add .zero).op.run x=(l.map fun b=>b.op.run x).sum := by
    intro l; induction l with
    | nil=>rfl
    | cons a l ih=>change a.op.run x+(l.foldr Base.add .zero).op.run x=_; rw [ih];rfl
  rw [bsum,h,List.map_ofFn,List.sum_ofFn]
  rfl

theorem bpow_run {k:Nat}{ctx:Fin k→Ty}(b:Base ctx)(e:Nat)(x:Env ctx):
    (bpow b e).op.run x=(b.op.run x)^e := by
  induction e with
  | zero=>rfl
  | succ n ih=>change (bpow b n).op.run x*b.op.run x=_;rw [ih,Nat.pow_succ]

def termBound {k:Nat}{ctx:Fin k→Ty}: {s:Ty}→CTerm k ctx s→Base ctx
  | _,.var j=>.sizeVar j
  | _,.app f ts=>bpow (.add (.add .one .one) (bsum fun j=>termBound (ts j))) (realizeCode f).exponent

theorem termBound_ok {k:Nat}{ctx:Fin k→Ty}(x:Env ctx):
    {s:Ty}→(t:CTerm k ctx s)→size s (eval x (realizeTerm t))≤(termBound t).op.run x
  | _,.var j=>Nat.le_refl _
  | _,.app f ts=>by
    change size _ ((realizeCode f).run (fun j=>eval x (realizeTerm (ts j))))≤
      (bpow (.add (.add .one .one) (bsum fun j=>termBound (ts j))) (realizeCode f).exponent).op.run x
    rw [bpow_run]
    change _≤(2+(bsum fun j=>termBound (ts j)).op.run x)^_
    rw [bsum_run]
    apply (realizeCode f).bound _ |>.trans
    apply Nat.pow_le_pow_left _ _
    exact Nat.add_le_add_left (Finset.sum_le_sum (fun j _=>termBound_ok x (ts j))) 2

def wrap {k:Nat}{ctx:Fin k→Ty}(t:CTerm k ctx .str):Code k ctx .str :=
  .comp (.bit (.var 0) (ctsubst (cweakSub .num) t)) (termBound t)

theorem wrap_exact {k:Nat}{ctx:Fin k→Ty}(t:CTerm k ctx .str)(x:Env ctx):
    (realizeCode (wrap t)).run x=eval x (realizeTerm t) := by
  apply Subtype.ext
  apply canon_ext ((realizeCode (wrap t)).run x).property (eval x (realizeTerm t)).property
  intro j
  change rawBit j ((comp _ _).run x).val ↔ _
  rw [eq537]
  have he : predicate (realizeMatrix (.bit (.var 0) (ctsubst (cweakSub .num) t))) j x ↔
      rawBit j (eval x (realizeTerm t)).val := by
    simp only [predicate,realizeMatrix,eval_bit,realizeTerm,eval]
    rw [realize_ctsubst]
    rw [eval_tsubst]
    rfl
  rw [he]
  constructor
  · exact And.right
  · intro h
    exact ⟨(rawBit_lt h).trans_le (termBound_ok x t),h⟩

#print axioms bsum_run
#print axioms bpow_run
#print axioms termBound_ok
#print axioms wrap_exact
end
end ATG.PaperII.BinaryCNTerm1071
