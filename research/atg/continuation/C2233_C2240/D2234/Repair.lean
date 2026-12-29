import Std
namespace D2234
-- Each residual peeling set spans all columns not selected in earlier sets.
-- A nonzero residual row therefore has a nonzero representative.
theorem peel_cover {W : Type} (S : Nat → List W) (good hit : W → Prop)
    (q : Nat) (w : W) (hw : good w) (hh : hit w)
    (spanHit : ∀ i, i ≤ q → (∀ j, j < i → w ∉ S j) → hit w →
      ∃ x ∈ S i, hit x)
    (fewBad : ¬ ∃ f : Fin (q+1) → W, Function.Injective f ∧
      ∀ i, hit (f i) ∧ ¬ good (f i))
    (disjoint : ∀ i j, i ≠ j → ∀ x, x ∈ S i → x ∉ S j) :
    ∃ i ≤ q, ∃ x ∈ S i, good x := by
  classical
  by_cases hx : ∃ i ≤ q, ∃ x ∈ S i, good x
  · exact hx
  · have hnot : ∀ i, i ≤ q → ∀ x ∈ S i, ¬ good x := by
      intro i hi x hmem hg
      exact hx ⟨i,hi,x,hmem,hg⟩
    have hsel : ∀ i : Fin (q+1), ∃ x ∈ S i.val, hit x := by
      intro i
      apply spanHit i.val (by omega) _ hh
      intro j hj hmem
      exact hnot j (by omega) w hmem hw
    let f : Fin (q+1) → W := fun i => Classical.choose (hsel i)
    have hspec : ∀ i, f i ∈ S i.val ∧ hit (f i) := fun i =>
      Classical.choose_spec (hsel i)
    apply False.elim
    apply fewBad
    refine ⟨f, ?_, fun i => ⟨(hspec i).2,hnot i.val (by omega) _ (hspec i).1⟩⟩
    intro i j he
    by_cases hij : i = j
    · exact hij
    · have hval : i.val ≠ j.val := by
        intro hv
        exact hij (Fin.ext hv)
      exact False.elim (disjoint _ _ hval _ (hspec i).1 (he ▸ (hspec j).1))
-- A repair decoder may output a small list of actual complete witnesses.
theorem selected_repair {W V : Type} (good : V → Prop) (L : W → List V)
    (S : Nat → List W) (repairable : W → Prop) (q : Nat)
    (cover : ∃ i ≤ q, ∃ x ∈ S i, repairable x)
    (decode : ∀ w, repairable w → ∃ v ∈ L w, good v) :
    ∃ i ≤ q, ∃ x ∈ S i, ∃ v ∈ L x, good v := by
  obtain ⟨i,hi,x,hx,hg⟩ := cover
  obtain ⟨v,hv,hg'⟩ := decode x hg
  exact ⟨i,hi,x,hx,v,hv,hg'⟩
-- Exact repair completion: bits outside a row-local paid erased set match;
-- a full genuine witness is among completions.
def complete {m : Nat} (mask w u : Fin m → Bool) : Prop :=
  ∀ i, mask i = false → u i = w i
theorem genuine_completion {m : Nat} (mask w u : Fin m → Bool)
    (Valid : (Fin m → Bool) → Prop)
    (actual : Valid u) (hmatch : ∀ i, mask i = false → w i = u i) :
    ∃ a, complete mask w a ∧ Valid a := by
  exact ⟨u, fun i hi => (hmatch i hi).symm, actual⟩
theorem completion_correct {m : Nat} (mask w u v : Fin m → Bool)
    (hu : complete mask w u) (hv : complete mask w v)
    (he : ∀ i, mask i = true → u i = v i) : u = v := by
  funext i
  cases hm : mask i
  · exact (hu i hm).trans (hv i hm).symm
  · exact he i hm
theorem cost_bound (r q k n : Nat) (hR : r ≤ n) (hQ : q+1 ≤ n)
    (hK : 2^k ≤ n) : (q+1)*r*2^k ≤ n*n*n := by
  exact Nat.mul_le_mul (Nat.mul_le_mul hQ hR) hK
#print axioms peel_cover
#print axioms selected_repair
#print axioms genuine_completion
#print axioms completion_correct
#print axioms cost_bound
end D2234
