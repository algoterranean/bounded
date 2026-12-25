import PaperIIMultiAnchorObstruction1072

namespace ATG.PaperII.MultiAnchor1072
open Set Filter
variable {I J : Type} (U : Ultrafilter I) (G : Set (Set I))
  (T : Set (Trans I)) (f : I → Word) (B : J → I → Word)

theorem exact_guard_type (W : Ultrafilter (I × Word))
    (hc : ∀ s∈G, sᶜ ∈ G) (h : extension U G T f B W) (s : Set I) (hs : s ∈ G) :
    (Prod.fst ⁻¹' s ∈ (W : Filter (I × Word))) ↔ s ∈ (U : Filter I) := by
  constructor
  · intro hp
    by_contra hn
    have hu : sᶜ ∈ (U : Filter I) := Ultrafilter.compl_mem_iff_notMem.mpr hn
    have hw := h.1 sᶜ ⟨hc s hs,hu⟩
    obtain ⟨p,hp'⟩ := Filter.nonempty_of_mem (Filter.inter_mem hp hw)
    exact hp'.2 hp'.1
  · intro hu
    exact h.1 s ⟨hs,hu⟩

theorem extension_unbounded (W : Ultrafilter (I × Word))
    (len : I → Nat) (hG : ∀ n,{x | n<len x} ∈ G)
    (hU : ∀ n,{x | n<len x} ∈ (U : Filter I))
    (h : extension U G T f B W) :
    ∀ n,{p : I × Word | n<len p.1} ∈ (W : Filter _) :=
  fun n => h.1 _ ⟨hG n,hU n⟩

theorem protected_extension_exact_PType [Nonempty J]
    (hg0 : (Set.univ : Set I) ∈ G)
    (hgI : ∀ s∈G,∀ t∈G,s∩t ∈ G)
    (hgC : ∀ s∈G,sᶜ ∈ G)
    (len : I → Nat) (hG : ∀ n,{x | n<len x} ∈ G)
    (hU : ∀ n,{x | n<len x} ∈ (U : Filter I))
    (cl : FiniteFPClosure T B) :
    (∃ W : Ultrafilter (I × Word),
        (∀ s∈G,(Prod.fst : I × Word → I) ⁻¹' s ∈ (W : Filter (I × Word)) ↔ s ∈ (U : Filter I)) ∧
        (∀ n,{p : I × Word | n<len p.1} ∈ (W : Filter _)) ∧
        {p : I × Word | V (f p.1) p.2 = true} ∈ (W : Filter _) ∧
        (∀ j t,t∈T → {p : I × Word | V (B j p.1) (t p.1 p.2) = false} ∈ (W : Filter _))) ↔
        ¬finiteReduction U G T f B := by
  rw [←protected_family_extension_iff U G T f B hg0 hgI cl]
  constructor
  · rintro ⟨W,hp,hu,hv,ht⟩
    exact ⟨W,fun s hs => (hp s hs.1).mpr hs.2,hv,ht⟩
  · rintro ⟨W,h⟩
    exact ⟨W,exact_guard_type U G T f B W hgC h,
      extension_unbounded U G T f B W len hG hU h,h.2.1,h.2.2⟩

#print axioms exact_guard_type
#print axioms extension_unbounded
#print axioms protected_extension_exact_PType
end ATG.PaperII.MultiAnchor1072
