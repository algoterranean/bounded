import PowerCut
import CanonicalV0Proof

namespace ATG.PowerCut
open ATG.TwoSorted FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter

/-- Literal closed positive exponent-record statement. The base b≥1 is
guarded; both b and n are ordinary number-sort quantifiers. -/
def PowerSentence : FullFormula :=
  .allN (.allN (.implies (.bounded (.le .one (.var 1)))
    (.someN (.someS (.bounded powerCheck)))))

theorem powerCheck_scope : formulaScoped 3 1 powerCheck := by
  simp [formulaScoped,termScoped,powerCheck,row]

theorem standard_power_sentence (n : NEnv stdModel) (s : SEnv stdModel) :
    Holds stdModel n s PowerSentence := by
  intro b k hb
  change (1 : Nat) ≤ (show Nat from b) at hb
  obtain ⟨m,X,_,h⟩ := standard_power_witness k b hb
  refine ⟨m,X,?_⟩
  apply (formula_local powerCheck powerCheck_scope
    (n:=fun j => if j=0 then m else if j=1 then k else b)
    (n':=push m (push k (push b n))) (s:=fun _ => X) (s':=push X s) ?_ ?_).mp h
  · intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i => omega
  · intro i hi; cases i with | zero => rfl | succ i => omega

noncomputable def B : canonicalCut.Num :=
  ⟨ofSeq (fun i => i+2),⟨1,(leM_seq _ _).mpr
    (Filter.Eventually.of_forall fun i => by simp)⟩⟩

theorem cut_power_false (s : SEnv canonicalCut) :
    ¬ Holds canonicalCut (fun _ => B) s PowerSentence := by
  intro h
  have hb : canonicalCut.le canonicalCut.one B := by
    change leM (standard 1) (ofSeq (fun i => i+2))
    exact (leM_seq _ _).mpr (Filter.Eventually.of_forall fun i => by omega)
  obtain ⟨m,X,hx⟩ := h B B hb
  apply cut_no_power_witness
  refine ⟨m,X,?_⟩
  apply (formula_local powerCheck powerCheck_scope
    (n:=push m (push B (push B (fun _=>B))))
    (n':=fun j => if j=0 then m else B) (s:=push X s) (s':=fun _ => X) ?_ ?_).mp hx
  · intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i =>
        cases i with
        | zero => rfl
        | succ i => omega
  · intro i hi; cases i with | zero => rfl | succ i => omega

theorem power_sentence_unprovable : ¬ Provable V0.Axiom PowerSentence := by
  let raw := ofStrings (fun _ => [])
  have hc : CanonS raw := (canonS_rep _).mpr (Filter.Eventually.of_forall fun _ => Or.inl rfl)
  have hp : Poly (Len raw) := std_poly 0
  let s : SEnv canonicalCut := fun _ => ⟨raw,hc,hp⟩
  exact canonicalCut_V0_nonproof PowerSentence (fun _=>B) s (cut_power_false s)

#print axioms powerCheck_scope
#print axioms standard_power_sentence
#print axioms cut_power_false
#print axioms power_sentence_unprovable
end ATG.PowerCut
