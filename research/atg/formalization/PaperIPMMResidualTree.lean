import PaperIPMMCommonSwitching

/-! Restrict an honest original query tree to the exact residual graph.
Fixed endpoints are answered without querying; every live endpoint is
renamed by the actual layer bijection. This never increases height. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {N k l : Nat}

theorem residual_backward (R : Restriction N k l) (G : Completion R) (j : Fin k) (v : Fin l) :
    (G.val j).symm ((freeName R j.succ v).val)=((freeName R j.castSucc) ((residualGraph R G j).symm v)).val := by
  apply (G.val j).injective
  rw [Equiv.apply_symm_apply,residual_step,Equiv.apply_symm_apply]

theorem fixed_backward (R : Restriction N k l) (G : Completion R) (j : Fin k) (v : Fixed R j.succ) :
    (G.val j).symm v.val= ((R.fixed j).symm v).val := by
  apply (G.val j).injective
  rw [Equiv.apply_symm_apply,G.property j ((R.fixed j).symm v),Equiv.apply_symm_apply]

def residualTree (R : Restriction N k l) : QueryTree N k→QueryTree l k
  | .leaf b=>.leaf b
  | .forward j v f=>
    if h:v∈R.live j.castSucc then
      .forward j ((freeName R j.castSucc).symm ⟨v,h⟩) (fun w=>residualTree R (f (freeName R j.succ w).val))
    else residualTree R (f (R.fixed j ⟨v,h⟩).val)
  | .backward j v f=>
    if h:v∈R.live j.succ then
      .backward j ((freeName R j.succ).symm ⟨v,h⟩) (fun w=>residualTree R (f (freeName R j.castSucc w).val))
    else residualTree R (f ((R.fixed j).symm ⟨v,h⟩).val)

theorem residualTree_eval (R : Restriction N k l) (G : Completion R) (T : QueryTree N k) :
    evaluate (residualGraph R G) (residualTree R T)=evaluate G.val T := by
  induction T with
  | leaf=>rfl
  | forward j v f ih=>
    unfold residualTree
    split
    · rename_i h
      simp only [evaluate,ih]
      have hh:=residual_step R G j ((freeName R j.castSucc).symm ⟨v,h⟩)
      rw [Equiv.apply_symm_apply] at hh
      rw [←hh]
    · rename_i h
      rw [ih]
      simp only [evaluate]
      rw [G.property j ⟨v,h⟩]
  | backward j v f ih=>
    unfold residualTree
    split
    · rename_i h
      simp only [evaluate,ih]
      have hh:=residual_backward R G j ((freeName R j.succ).symm ⟨v,h⟩)
      rw [Equiv.apply_symm_apply] at hh
      rw [←hh]
    · rename_i h
      rw [ih]
      simp only [evaluate]
      rw [fixed_backward R G j ⟨v,h⟩]

theorem heightLE_mono (T : QueryTree N k) (a b : Nat) (hab:a≤b) (h:HeightLE a T) :
    HeightLE b T := by
  induction T generalizing a b with
  | leaf=>cases b <;> trivial
  | forward j v f ih=>
    cases a with
    | zero=>contradiction
    | succ a=>cases b with
      | zero=>omega
      | succ b=>exact fun w=>ih w a b (by omega) (h w)
  | backward j v f ih=>
    cases a with
    | zero=>contradiction
    | succ a=>cases b with
      | zero=>omega
      | succ b=>exact fun w=>ih w a b (by omega) (h w)

theorem residualTree_height (R : Restriction N k l) (T : QueryTree N k) (d : Nat) (h:HeightLE d T) :
    HeightLE d (residualTree R T) := by
  induction T generalizing d with
  | leaf=>cases d <;> trivial
  | forward j v f ih=>
    cases d with
    | zero=>contradiction
    | succ d=>
      unfold residualTree
      split
      · exact fun w=>ih _ d (h _)
      · exact heightLE_mono _ d (d+1) (by omega) (ih _ d (h _))
  | backward j v f ih=>
    cases d with
    | zero=>contradiction
    | succ d=>
      unfold residualTree
      split
      · exact fun w=>ih _ d (h _)
      · exact heightLE_mono _ d (d+1) (by omega) (ih _ d (h _))

theorem residual_endpoint (R : Restriction N k l) (G : Completion R) (a b : Fin l) :
    Endpoint G.val (freeName R 0 a).val (freeName R (Fin.last k) b).val ↔ Endpoint (residualGraph R G) a b := by
  unfold Endpoint
  have h:=residual_frame R G (Fin.last k) a
  change frame G.val k (freeName R 0 a).val=(freeName R (Fin.last k) (frame (residualGraph R G) k a)).val at h
  rw [h]
  constructor
  · intro hh
    exact (freeName R (Fin.last k)).injective (Subtype.ext hh)
  · intro hh
    rw [hh]

#print axioms residual_backward
#print axioms fixed_backward
#print axioms residualTree_eval
#print axioms heightLE_mono
#print axioms residualTree_height
#print axioms residual_endpoint
end
end PaperI.PMM
