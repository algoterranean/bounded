import Rank3036
namespace A3102
open RankBoundary3036

/-- Linear image of a finite span, certified on generators only. -/
theorem span_linear_image (f : Nat → Nat) (bs cs : List Nat)
    (fzero : f 0 = 0) (flin : ∀ x y,f (x ^^^ y)=f x ^^^ f y)
    (hgen : ∀ b ∈ bs,f b∈span cs) {x : Nat} (hx : x∈span bs) :
    f x ∈ span cs := by
  induction bs generalizing x with
  | nil =>
    simp [span] at hx
    subst x
    rw [fzero]
    exact span_zero cs
  | cons b bs ih =>
    simp only [span,List.mem_append,List.mem_map] at hx
    rcases hx with hx|⟨z,hz,rfl⟩
    · exact ih (fun a ha=>hgen a (by simp [ha])) hx
    · rw [flin]
      exact span_xor _ (hgen b (by simp))
        (ih (fun a ha=>hgen a (by simp [ha])) hz)

def InCoset (off : Nat) (bs : List Nat) (x : Nat) : Prop := x ^^^ off ∈ span bs

/-- The linear part need only preserve the supplied basis and the actual
    origin image must remain in the coset. All inputs in the affine
    set are therefore preserved, regardless of adaptive map selection. -/
theorem affine_map_preserves (off : Nat) (bs : List Nat)
    (f : Nat→Nat) (k : Nat)
    (fzero : f 0=0) (flin : ∀ x y,f (x ^^^ y)=f x ^^^ f y)
    (hgen : ∀ b ∈ bs,f b∈span bs)
    (hoff : InCoset off bs (f off ^^^ k))
    (x : Nat) (hx : InCoset off bs x) :
    InCoset off bs (f x ^^^ k) := by
  have h1 := span_linear_image f bs bs fzero flin hgen hx
  have h2 := span_xor bs h1 hoff
  have he : f (x ^^^ off) ^^^ (f off ^^^ k ^^^ off) = f x ^^^ k ^^^ off := by
    rw [flin]
    rw [Nat.xor_assoc (f x) (f off), ←Nat.xor_assoc (f off) (f off ^^^ k) off,
      ←Nat.xor_assoc (f off) (f off) k, Nat.xor_self, Nat.zero_xor]
    rw [←Nat.xor_assoc]
  unfold InCoset
  exact he ▸ h2

/-- Truly arbitrary finite update schedule selected from the actual
    history. No common number of updates or short selector is assumed. -/
theorem schedule_invariant (off : Nat) (bs : List Nat)
    (updates : List (Nat→Nat)) (start : Nat)
    (hstart : InCoset off bs start)
    (hstep : ∀ f ∈ updates, ∀ x, InCoset off bs x→InCoset off bs (f x)) :
    InCoset off bs (updates.foldl (fun x f=>f x) start) := by
  induction updates generalizing start with
  | nil => exact hstart
  | cons f fs ih =>
    apply ih
    · exact hstep f (by simp) _ hstart
    · intro g hg x hx
      exact hstep g (by simp [hg]) x hx

def wordOfMask (n x : Nat) : List Bool := List.ofFn (fun i : Fin n=>x.testBit i)
def affineWords (n off : Nat) (bs : List Nat) : List (List Bool) :=
  (span bs).map (fun x=>wordOfMask n (x ^^^ off))

theorem affine_words_length (n off : Nat) (bs : List Nat) :
    (affineWords n off bs).length = 2^bs.length := by
  simp [affineWords,span_length]

theorem affine_words_cover (n off : Nat) (bs : List Nat) {x : Nat}
    (hx : InCoset off bs x) : wordOfMask n x∈affineWords n off bs := by
  apply List.mem_map.mpr
  refine ⟨x ^^^ off,hx,?_⟩
  change wordOfMask n ((x ^^^ off) ^^^ off) = wordOfMask n x
  rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

#print axioms span_linear_image
#print axioms affine_map_preserves
#print axioms schedule_invariant
#print axioms affine_words_length
#print axioms affine_words_cover
end A3102
