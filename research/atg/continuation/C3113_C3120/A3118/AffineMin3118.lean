import Affine3102
import Reach3118
namespace A3118
open A3102 RankBoundary3036

/-- Any common closed affine invariant containing the seed origin and
    the current coset must contain a new image direction. It cannot
    escape by choosing a different basis. Target origin normalized to
    the shared seed (a point of any admissible target). -/
theorem forced_affine_expansion (ts : List Map) (off : Nat) (bs target : List Nat)
    (included : ∀ x, InCoset off bs x → InCoset off target x)
    (closed : ∀ f∈ts,∀ x,InCoset off target x →
      ∃ y,f x=some y ∧ InCoset off target y)
    (f : Map) (hf : f∈ts) (x y : Nat)
    (hx : InCoset off bs x) (hy : f x=some y) :
    ∀ z,InCoset off ((y ^^^ off)::bs) z → InCoset off target z := by
  obtain ⟨u,hu,hut⟩:=closed f hf x (included x hx)
  rw [hy] at hu
  cases hu
  have oldSpan : ∀ v∈span bs,v∈span target := by
    intro v hv
    have h1 : InCoset off bs (v ^^^ off) := by
      unfold InCoset
      rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]
      exact hv
    have h2 := included _ h1
    unfold InCoset at h2
    rwa [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at h2
  intro z hz
  unfold InCoset at hz ⊢
  simp only [span,List.mem_append,List.mem_map] at hz
  rcases hz with hz|⟨v,hv,he⟩
  · exact oldSpan _ hz
  · rw [←he]
    exact span_xor _ hut (oldSpan _ hv)

/-- Undefinedness at a forced affine point defeats every candidate
    total common affine invariant containing current coset. -/
theorem forced_partial_failure (ts : List Map) (off : Nat) (bs target : List Nat)
    (included : ∀ x,InCoset off bs x→InCoset off target x)
    (closed : ∀ f∈ts,∀ x,InCoset off target x →
      ∃ y,f x=some y ∧ InCoset off target y)
    (f : Map) (hf : f∈ts) (x : Nat) (hx : InCoset off bs x) (bad : f x=none) : False := by
  obtain ⟨y,hy,_⟩:=closed f hf x (included x hx)
  rw [bad] at hy
  contradiction

#print axioms forced_affine_expansion
#print axioms forced_partial_failure
end A3118
