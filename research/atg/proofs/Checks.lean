import Std

/- Finite selection after compactness. No assertion that Lean has formalized
   completeness, compactness, asymptotic cost, or the native simulation. -/
namespace TrackA
variable {E Y : Type}

def firstHit (W : E → Y → Bool) (fallback : Y) (e : E) :
    List (E → Y) → Y
  | [] => fallback
  | f :: fs => if W e (f e) then f e else firstHit W fallback e fs

theorem select_of_cover (W : E → Y → Bool) (fallback : Y)
    (terms : List (E → Y)) (e : E)
    (h : ∃ f ∈ terms, W e (f e) = true) :
    W e (firstHit W fallback e terms) = true := by
  induction terms with
  | nil => simp at h
  | cons g gs ih =>
    simp only [firstHit]
    split
    · assumption
    · next hg =>
      apply ih
      obtain ⟨f, hf, good⟩ := h
      rcases List.mem_cons.mp hf with eq | mem
      · subst f
        contradiction
      · exact ⟨f, mem, good⟩

theorem miss_all (W : E → Y → Bool) (fallback : Y)
    (valid : E → Prop) (terms : List (E → Y))
    (defeat : ∃ e, valid e ∧ W e (firstHit W fallback e terms) = false) :
    ∃ e, valid e ∧ ∀ f ∈ terms, W e (f e) = false := by
  obtain ⟨e, he, miss⟩ := defeat
  refine ⟨e, he, ?_⟩
  intro f hf
  cases h : W e (f e) with
  | false => rfl
  | true =>
    have hw := select_of_cover W fallback terms e ⟨f, hf, h⟩
    simp [miss] at hw

/- Truth of just one of two incompatible witnesses is already enough
   to select a failed challenge when success on both is impossible. -/
theorem two_menu (S : E → Y → Bool) (e : E) (a b : Y)
    (excl : ¬ (S e a = true ∧ S e b = true)) :
    S e (if S e a then b else a) = false := by
  cases h : S e a <;> simp [h] at excl ⊢
  assumption

/- PI-2. Integer form of the inclusion-exclusion step for binary alphabets. -/
theorem triple_step (x y z xc yc zc total : Int)
    (hx : x + xc = total) (hy : y + yc = total) (hz : z + zc = total)
    (same : total - (xc + yc + zc) + (x + y + z) = 0) :
    zc = x + y := by omega
end TrackA

#print axioms TrackA.select_of_cover
#print axioms TrackA.miss_all
#print axioms TrackA.two_menu
#print axioms TrackA.triple_step
