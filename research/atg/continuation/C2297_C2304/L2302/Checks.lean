import Std
namespace L2302

theorem activated_cover_no_failure {F W Z : Type}
    (Val : F → W → Prop) (active : F → Prop) (Hit : F → Prop)
    (Q : F → W → Z → Prop) (reply : F → Z)
    (hAct : ∀ f w, Val f w → active f)
    (hCover : ∀ f, active f → Hit f)
    (hYes : ∀ f, Hit f → ∀ w, Q f w (reply f))
    (hNo : ∀ f, ¬ Hit f → ∀ w, ¬Val f w → Q f w (reply f))
    (f : F) (w : W) : Q f w (reply f) := by
  classical
  by_cases h : Hit f
  · exact hYes f h w
  · exact hNo f h w (fun hv => h (hCover f (hAct f w hv)))

theorem valid_challenge_activates_on_own_port {A F W : Type}
    (source : A → Nat → F × W) (Val : F → W → Prop)
    (a : A) (j : Nat) (h : Val (source a j).1 (source a j).2) :
    ∃ b i, (source b i).1 = (source a j).1 ∧ Val (source b i).1 (source b i).2 :=
  ⟨a,j,rfl,h⟩

theorem all_covered_defeats_disjunction {F W Z : Type}
    (Q : F → W → Z → Prop) (Fj : Nat → F) (wj : Nat → W)
    (zj : Nat → Z) (k : Nat)
    (h : ∀ j, j < k → Q (Fj j) (wj j) (zj j)) :
    ¬ ∃ j, j < k ∧ ¬ Q (Fj j) (wj j) (zj j) := by
  intro hn
  obtain ⟨j,hj,hq⟩ := hn
  exact hq (h j hj)

theorem port_hit_cover {F W : Type}
    (Val : F → W → Prop) (short : W → Prop) (basis : List W)
    (spanHit : ∀ f, (∃ w, short w ∧ Val f w) → ∃ v, v ∈ basis ∧ Val f v)
    (f : F) (w : W) (hs : short w) (hv : Val f w) :
    ∃ v, v ∈ basis ∧ Val f v := spanHit f ⟨w,hs,hv⟩

theorem longer_budget {N r h C : Nat} (hRank : 2*N ≤ r*h)
    (hFit : r*h ≤ 2*C) : N ≤ C := by omega

theorem slot_cost (ws : List (List Bool)) (B : Nat)
    (h : ∀ w ∈ ws, w.length ≤ B) :
    (ws.map (fun w => 2*w.length+2)).sum ≤ ws.length*(2*B+2) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have hw : w.length ≤ B := h w (by simp)
    have ht : ∀ v ∈ ws, v.length ≤ B := fun v hv => h v (List.mem_cons_of_mem w hv)
    have hTail := ih ht
    simp [List.length_cons, Nat.add_mul]
    omega

theorem winning_forces_uncovered {F W Z : Type}
    (Val : F → W → Prop) (Hit : F → Prop) (Q : F → W → Z → Prop)
    (reply : F → Z)
    (hY : ∀ f w, Hit f → Q f w (reply f))
    (hN : ∀ f w, ¬ Hit f → ¬ Val f w → Q f w (reply f))
    (f : F) (w : W) (hBad : ¬ Q f w (reply f)) :
    ¬ Hit f ∧ Val f w := by
  classical
  have hn : ¬ Hit f := fun h => hBad (hY f w h)
  exact ⟨hn, Classical.byContradiction (fun h => hBad (hN f w hn h))⟩

#print axioms activated_cover_no_failure
#print axioms valid_challenge_activates_on_own_port
#print axioms all_covered_defeats_disjunction
#print axioms port_hit_cover
#print axioms longer_budget
#print axioms slot_cost
#print axioms winning_forces_uncovered
end L2302
