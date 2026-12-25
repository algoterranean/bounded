import PaperIVSeries1083ReferenceSyntax
import PaperIVSeries1083ReferenceNumeric

namespace ATG.PaperIVSeries1083
open ATG.TwoSorted PaperI.NativeFormula ATG.PaperIVSeries1083.Gate
open ATG.PaperIVSeries1082 ATG.PaperIVSeries1082.Word
open ATG.PaperIVSeries1080.Candidate (conj)
set_option maxHeartbeats 2000000

def numEnv (l t b : Nat) : NEnv listModel := fun i=>if i=0 then l else if i=1 then t else b
def strEnv (X Y : List Bool) : SEnv listModel := fun i=>if i=0 then Y else X

theorem numeral_exact (n : NEnv listModel) (s : SEnv listModel) (v d : Nat) :
    evalTerm listModel n s (nE v d)=v := by
  unfold nE
  induction v with
  | zero=>rfl
  | succ v ih=>
    change listModel.add (evalTerm listModel n s (Nat.rec (.zero : NTerm) (fun _ a=>.add a .one) v)) listModel.one=v+1
    rw [ih]
    rfl

/-- Exact input part of the literal checker: the concrete marked MSB
payload binds the decoded primary little-endian field. -/
theorem input_literal_sound (l t b : Nat) (X Y : List Bool)
    (h:Eval listModel (numEnv l t b) (strEnv X Y) (inputLiteral (kT (free 0)) (free 0) 0)) :
    val (6*l+30) Y 0=binPrefix X l := by
  simp only [inputLiteral,conj,kT,bitF,PaperI.NativeFormula.and,PaperI.NativeFormula.not,
    imp,all,existsN,iff,lt,le,eq,bit,add,mul,free,succ,zero,one,len,Eval,evalTerm,listModel,
    numEnv,strEnv,push,Nat.reduceSub,Nat.reduceAdd,Nat.one_ne_zero,if_true,if_false,numeral_exact,
    true_and,and_true] at h
  simp only [nE,evalTerm,listModel,Nat.zero_add,Nat.add_zero,
    Nat.reduceAdd,Nat.zero_mul] at h
  have hdata:=h.2.2
  norm_num at hdata
  change ∀ j≤(6*l+30)+(6*l+30), j≠(6*l+30)+(6*l+30) →
    (j≤l → j≠l → ∃ i, i≤l ∧ (i≤l ∧ i≠l) ∧ i+j+1=l ∧
      ((Y.getD j false=true→X.getD i false=true) ∧ (X.getD i false=true→Y.getD j false=true))) ∧
    (l≤j→Y.getD j false=false) at hdata
  unfold val
  apply input_decode _ _ _ _ (by omega)
  · intro j hj
    obtain ⟨hlo,hhi⟩:=hdata j (by omega) (by omega)
    obtain ⟨i,hiB,⟨hi',hiNE⟩,he,hforward,hback⟩:=hlo (by omega) (by omega)
    refine ⟨i,by omega,by omega,?_⟩
    simp only [readRow,Nat.zero_mul,Nat.zero_add]
    apply (bool_eq_iff _ _).mp
    exact ⟨hforward,hback⟩
  · intro j hj hj'
    obtain ⟨hlo,hhi⟩:=hdata j (by omega) (by omega)
    simp only [readRow,Nat.zero_mul,Nat.zero_add]
    exact hhi hj'

theorem literal_reference_input_value (l t b : Nat) (X Y : List Bool)
    (h : Eval listModel (numEnv l t b) (strEnv X Y) referenceFormula) :
    val (6*l+30) Y 0=binPrefix X l :=
  input_literal_sound l t b X Y h.2.2.2.2.2.2.1

theorem literal_reference_number_bounds (l t b : Nat) (X Y : List Bool)
    (h : Eval listModel (numEnv l t b) (strEnv X Y) referenceFormula) :
    0<t ∧ t≤l+3 ∧ b≤1 := by
  have h0:=h.1
  have h1:=h.2.1
  have h2:=h.2.2.1
  change (0≤t ∧ 0≠t) at h0
  change t≤l+3 at h1
  change b≤1 at h2
  exact ⟨by omega,h1,h2⟩

end ATG.PaperIVSeries1083
