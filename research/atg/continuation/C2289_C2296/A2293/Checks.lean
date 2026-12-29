import Std
namespace A2293
theorem clause_subsumed {L : Type} (holds : L → Prop) (A C : L → Prop)
 (subset : ∀ l, A l → C l) (h : ∃ l, A l ∧ holds l) :
 ∃ l, C l ∧ holds l := by
 obtain ⟨l,ha,hl⟩ := h
 exact ⟨l,subset l ha,hl⟩
theorem guard_project {W L : Type} (guard : W → Prop) (clause : L → W → Prop)
 (guarded : ∀ l w, ¬ guard w ∨ clause l w) (w : W) (hg : guard w) :
 ∀ l, clause l w := by
 intro l
 exact (guarded l w).elim (fun h => False.elim (h hg)) id
theorem relative_no {W G A : Type} (F R : W → Prop) (V : A → Prop)
 (active : G → W → Prop) (decode : G → W → A)
 (residual : ∀ w, F w → (∀ g, ¬ active g w) → R w)
 (unsat : ∀ w, ¬ R w)
 (copy : ∀ g w, F w → active g w → V (decode g w))
 (w : W) (hw : F w) : ∃ a, V a := by
 classical
 by_cases h : ∃ g, active g w
 · obtain ⟨g,hg⟩ := h
   exact ⟨decode g w,copy g w hw hg⟩
 · exact False.elim (unsat w (residual w hw (fun g hg => h ⟨g,hg⟩)))
theorem residual_yes {W : Type} (F R : W → Prop) (lift : W → W)
 (hs : ∀ w, R w → F (lift w)) (w : W) (hw : R w) : F (lift w) := hs w hw
theorem backdoor_branch_no {W B : Type} (R : W → Prop) (branch : W → B)
 (S : B → W → Prop) (h : ∀ w, R w → S (branch w) w)
 (hNo : ∀ b w, ¬ S b w) : ¬ ∃ w, R w := by
 intro hx
 obtain ⟨w,hw⟩ := hx
 exact hNo (branch w) w (h w hw)
theorem triple_approx (chosen triples optimal : Nat)
 (hc : chosen = 3*triples) (h : triples ≤ optimal) : chosen ≤ 3*optimal := by omega
#print axioms clause_subsumed
#print axioms guard_project
#print axioms relative_no
#print axioms residual_yes
#print axioms backdoor_branch_no
#print axioms triple_approx
end A2293
