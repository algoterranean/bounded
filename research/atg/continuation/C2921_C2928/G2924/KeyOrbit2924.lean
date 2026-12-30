import Std
namespace ATG.KeyOrbit2924

def foldMoves {X : Type} : List (X → X) → X → X
 | [], x => x
 | f::fs, x => foldMoves fs (f x)

theorem key_transport {X K : Type} (valid : X → Prop) (key : X → K)
    (moves : List (X → X))
    (h : ∀ f ∈ moves, ∀ x, valid x → valid (f x) ∧ key (f x) = key x)
    (x : X) (hx : valid x) :
    valid (foldMoves moves x) ∧ key (foldMoves moves x) = key x := by
  induction moves generalizing x with
  | nil => exact ⟨hx,rfl⟩
  | cons f fs ih =>
    obtain ⟨hv,hk⟩ := h f (by simp) x hx
    obtain ⟨hv',hk'⟩ := ih (fun g hg => h g (by simp [hg])) (f x) hv
    exact ⟨hv',hk'.trans hk⟩

-- First-hit only needs a candidate satisfying the SAME raw key, not the
-- identical projected witness. No cardinality bound on prior projections.
theorem one_candidate {X K S W : Type}
    (V : X → Prop) (key : X → K) (seed : X → S) (out : X → W)
    (Val : K → W → Prop) (canonical : K → S) (reduce : X → X) (decode : S → W)
    (hred : ∀ x, V x → V (reduce x) ∧ key (reduce x) = key x ∧
      seed (reduce x) = canonical (key x))
    (hdec : ∀ x, V x → decode (seed x) = out x)
    (hval : ∀ x, V x → Val (key x) (out x))
    (x : X) (hx : V x) : Val (key x) (decode (canonical (key x))) := by
  obtain ⟨hv,hk,hs⟩ := hred x hx
  have hw := hval (reduce x) hv
  rw [← hdec (reduce x) hv, hk, hs] at hw
  exact hw

theorem menu_first_hit {X K S W : Type}
    (V : X → Prop) (key : X → K) (seed : X → S) (out : X → W)
    (Val : K → W → Prop) (reps : K → List S) (reduce : X → X) (decode : S → W)
    (hred : ∀ x, V x → V (reduce x) ∧ key (reduce x) = key x ∧
      seed (reduce x) ∈ reps (key x))
    (hdec : ∀ x, V x → decode (seed x) = out x)
    (hval : ∀ x, V x → Val (key x) (out x))
    (x : X) (hx : V x) :
    ∃ w ∈ (reps (key x)).map decode, Val (key x) w := by
  obtain ⟨hv,hk,hs⟩ := hred x hx
  refine ⟨decode (seed (reduce x)), List.mem_map.mpr ⟨_,hs,rfl⟩, ?_⟩
  rw [hdec (reduce x) hv, ← hk]
  exact hval (reduce x) hv

-- A single global roster is still expensive when distinct raw keys have
-- disjoint satisfying-witness classes. Each checked key must be represented
-- in its classifier image, independently of the local roster theorem.
theorem global_roster_image {K W : Type}
    (Val : K → W → Prop) (classify : W → K) (keys : List K) (menu : List W)
    (hclass : ∀ k w, Val k w → classify w = k)
    (hcover : ∀ k ∈ keys, ∃ w ∈ menu, Val k w) :
    ∀ k ∈ keys, k ∈ menu.map classify := by
  intro k hk
  obtain ⟨w,hw,hv⟩ := hcover k hk
  exact List.mem_map.mpr ⟨w,hw,hclass k w hv⟩

-- A literal identity matrix can coexist with one verifying answer per key.
theorem identity_support {W : Type} (valid : W → Prop) (a b : W)
    (ha : valid a) : (valid a ∧ a=b) ↔ a=b := by simp [ha]

def syn (a b c : Bool) := a ^^ b ^^ c
theorem canonical_syn (a b c : Bool) : syn (syn a b c) false false = syn a b c := by
  cases a <;> cases b <;> cases c <;> decide

theorem flip_syn (a b c : Bool) : syn (!a) (!b) c = syn a b c := by
  cases a <;> cases b <;> cases c <;> decide

#print axioms key_transport
#print axioms one_candidate
#print axioms menu_first_hit
#print axioms global_roster_image
#print axioms identity_support
#print axioms canonical_syn
#print axioms flip_syn
end ATG.KeyOrbit2924
