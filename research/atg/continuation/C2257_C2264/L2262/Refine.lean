import Std
namespace L2262

-- Rank increments of a column restriction cannot exceed the global
-- increment d. Dimensions below are represented natural ranks.
theorem trellis_refine (p s r p' s' r' d : Nat)
    (hP : p'≤p+d) (hS : s'≤s+d) (hR : r'=r+d)
    (hOld : r≤p+s) :
    p'+s'-r' ≤ p+s-r+d := by omega

theorem trellis_refine_reverse (p s r p' s' r' d : Nat)
    (hP : p≤p') (hS : s≤s') (hR : r'=r+d) :
    p+s-r ≤ (p'+s'-r')+d := by omega

theorem exterior_budget (j j' k h d : Nat)
    (h1 : j+k≤h) (hr : j'≤j+d) : j'+k≤h+d := by omega

-- Uniform slice cardinality arithmetic: every one of 2^d images has
-- 2^k preimages in an affine linear projection with fixed kernel.
theorem projection_size (d k : Nat) : 2^(d+k)=2^d*2^k := by
  exact Nat.pow_add 2 d k

theorem sum_bound (xs : List Nat) (b : Nat)
    (h : ∀ x ∈ xs, x≤b) : xs.sum≤xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx:=h x (by simp)
    have ht:=ih (fun z hz => h z (by simp [hz]))
    simp only [List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

-- If total accepting mass is larger than the given per-slice bound
-- times number of fibers then at least one point slice exceeds it.
theorem some_slice (xs : List Nat) (b : Nat)
    (h : xs.length*b < xs.sum) : ∃ x∈xs,b<x := by
  classical
  by_cases ex : ∃ x∈xs,b<x
  · exact ex
  · exact False.elim (Nat.not_lt_of_ge (sum_bound xs b (fun x hx => Nat.le_of_not_lt (fun hlt => ex ⟨x,hx,hlt⟩))) h)

-- Paired exact representatives preserve every middle word, even
-- after an additional public point constraint is conjoined.
theorem pair_refined {L M R : Type} (V : L→M→R→Prop)
    (P : L→M→R→Prop) (l l' : L) (r r' : R)
    (hl : ∀ m r, V l m r ↔ V l' m r)
    (hr : ∀ l m, V l m r ↔ V l m r')
    (hlP : ∀ m r, P l m r ↔ P l' m r)
    (hrP : ∀ l m, P l m r ↔ P l m r')
    (m : M) :
    (V l m r ∧ P l m r) ↔ (V l' m r' ∧ P l' m r') := by
  constructor
  · rintro ⟨hv,hp⟩
    exact ⟨(hr l' m).mp ((hl m r).mp hv),(hrP l' m).mp ((hlP m r).mp hp)⟩
  · rintro ⟨hv,hp⟩
    exact ⟨(hl m r).mpr ((hr l' m).mpr hv),(hlP m r).mpr ((hrP l' m).mpr hp)⟩

theorem point_advice {R Y S W : Type} (V : R→W→Prop)
    (decode : R→Y→S→W) (points : List Y) (tapes : List S)
    (r : R) (covered : (∃ w,V r w) →
      ∃ y∈points, ∃ s∈tapes, V r (decode r y s)) :
    (∃ y∈points,∃ s∈tapes,V r (decode r y s)) ↔ ∃ w,V r w := by
  constructor
  · rintro ⟨y,_,s,_,h⟩; exact ⟨decode r y s,h⟩
  · exact covered

#print axioms trellis_refine
#print axioms trellis_refine_reverse
#print axioms exterior_budget
#print axioms projection_size
#print axioms sum_bound
#print axioms some_slice
#print axioms pair_refined
#print axioms point_advice
end L2262
