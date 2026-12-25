import PaperIPumpingLiteral1072
import PaperIIIV0MoreArith

/-! Actual bounded old-language selector for the marked word
uv^kxy^kz. This is a bitwise copy of the supplied word, not a new
unbounded sequence or assumed concatenation function. -/
namespace ATG.PaperIPumpingRepeatSelector1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModEntail
open ATG.PaperIPumpingLiteral1072 ATG.GrammarClosed

def repSelector : Formula :=
  let p:=free 0
  let k:=free 1
  let u:=free 2
  let v:=free 3
  let x:=free 4
  let y:=free 5
  let z:=free 6
  let first:=add u v
  let middle:=add first x
  let last:=add middle y
  let firstK:=add u (mul k v)
  let middleK:=add firstK x
  let lastK:=add middleK (mul k y)
  let m:=add lastK z
  (or (eq p m)
    (or (and (lt p u) (bit p 0))
      (or (ex k fun j=>ex v fun i=>conj [lt j k,lt i v,eq p (add (add u (mul j v)) i),bit (add u i) 0])
        (or (ex x fun i=>conj [lt i x,eq p (add firstK i),bit (add first i) 0])
          (or (ex k fun j=>ex y fun i=>conj [lt j k,lt i y,eq p (add (add middleK (mul j y)) i),bit (add middle i) 0])
            (ex z fun i=>conj [lt i z,eq p (add lastK i),bit (add last i) 0])))))) 0

def repEnv (M:Model) (k u v x y z:M.Num):NEnv M :=
  fun j=>if j=0 then k else if j=1 then u else if j=2 then v else if j=3 then x else if j=4 then y else z

def Desired (M:Model)(k u v x y z p:M.Num)(F:M.Str):Prop :=
  let first:=M.add u v
  let middle:=M.add first x
  let last:=M.add middle y
  let firstK:=M.add u (M.mul k v)
  let middleK:=M.add firstK x
  let lastK:=M.add middleK (M.mul k y)
  p=M.add lastK z ∨ (strict M p u ∧ M.bit p F) ∨
  (∃ j,M.le j k ∧ ∃ i,M.le i v ∧ strict M j k ∧ strict M i v ∧
    p=M.add (M.add u (M.mul j v)) i ∧ M.bit (M.add u i) F) ∨
  (∃ i,M.le i x ∧ strict M i x ∧ p=M.add firstK i ∧ M.bit (M.add first i) F) ∨
  (∃ j,M.le j k ∧ ∃ i,M.le i y ∧ strict M j k ∧ strict M i y ∧
    p=M.add (M.add middleK (M.mul j y)) i ∧ M.bit (M.add middle i) F) ∨
  (∃ i,M.le i z ∧ strict M i z ∧ p=M.add lastK i ∧ M.bit (M.add last i) F)

set_option maxHeartbeats 1800000 in
theorem selector_eval (M:Model)(k u v x y z p:M.Num)(F:M.Str):
    Eval M (push p (repEnv M k u v x y z)) (fun _=>F) repSelector ↔
      Desired M k u v x y z p F := by
  simp [repSelector,repEnv,Desired,conj,ex,eq,lt,add,mul,free,bit,
    GrammarParseFormula.or,GrammarParseFormula.and,Eval,evalTerm,push,strict,V0.lt]

theorem desired_mark (M:Model)(k u v x y z:M.Num)(F:M.Str) :
    Desired M k u v x y z (RepLength M k u v x y z) F := Or.inl rfl

theorem desired_word (M:Model)(HV:Satisfies M V0.Axiom)
    (ss:SEnv M)(k u v x y z:M.Num)(F:M.Str):
    ∃ W:M.Str,Marked M (RepLength M k u v x y z) W ∧
      ∀ i,strict M i (suc M (RepLength M k u v x y z)) →
        (M.bit i W↔Desired M k u v x y z i F) := by
  let A:=basic_facts M HV ss
  let m:=RepLength M k u v x y z
  obtain ⟨W,hW,hw⟩:=comprehension_of_satisfies M HV repSelector
    (repEnv M k u v x y z) (fun _=>F) (suc M m)
  have hsel (i:M.Num)(hi:strict M i (suc M m)):
      M.bit i W↔Desired M k u v x y z i F :=
    (hw i hi).trans (selector_eval M k u v x y z i F)
  have hm: M.bit m W := (hsel _ ((A.B11 _ _).mp (le_refl A _))).mpr (desired_mark M k u v x y z F)
  have hlen : M.length W=suc M m := A.B7 _ _ hW (suc_le_of_strict A _ _ (A.L1 m W hm))
  exact ⟨W,⟨hlen,hm⟩,hsel⟩

#print axioms selector_eval
#print axioms desired_mark
#print axioms desired_word
end ATG.PaperIPumpingRepeatSelector1075
