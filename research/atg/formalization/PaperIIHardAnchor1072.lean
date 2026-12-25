import PaperIIStrictCone1072

/-! Actual ultrafilter hard input anchor from the ordinary finite
portfolio no-search premise. Not a unary hard family: index is the
whole actual raw formula. The two finite native routine-closure
requirements are explicitly inherited from hard_portfolio_unbounded. -/
namespace ATG.PaperII.HardAnchor1072
open Set Filter ConePackedFilter
abbrev V := RawParser.verify
variable (FP : (Word → Word) → Prop)

def hardSlice (n : Nat) (l : List (Word → Word)) : Set Word :=
  {x | n < x.length ∧ (∃ w,V x w = true) ∧ ∀ h∈l,V x (h x) ≠ true}

def hardBasis : FilterBasis Word where
  sets := {E | ∃ n l,(∀ h∈l,FP h) ∧ E = hardSlice n l}
  nonempty := ⟨hardSlice 0 [],0,[],by simp,rfl⟩
  inter_sets := by
    rintro X Y ⟨n,l,hl,rfl⟩ ⟨m,r,hr,rfl⟩
    refine ⟨hardSlice (max n m) (l++r),?_,?_⟩
    · exact ⟨max n m,l++r,fun h hm => (List.mem_append.mp hm).elim (hl h) (hr h),rfl⟩
    · intro x hx
      refine ⟨⟨lt_of_le_of_lt (le_max_left _ _) hx.1,hx.2.1,?_⟩,⟨lt_of_le_of_lt (le_max_right _ _) hx.1,hx.2.1,?_⟩⟩
      · exact fun h hh => hx.2.2 h (List.mem_append_left _ hh)
      · exact fun h hh => hx.2.2 h (List.mem_append_right _ hh)

theorem hardBasis_neBot (dummy : Word)
    (noSolver : NoUniformSearch V FP)
    (portfolioFP : ∀ l, (∀ h∈l,FP h) → FP (runPortfolio V dummy l))
    (hardwire : ∀ h : Word → Word,∀ n : Nat,FP h →
      ∃ h',FP h' ∧
       (∀ x,x.length≤n → (∃ w,V x w=true) → V x (h' x)=true) ∧
       (∀ x,n<x.length → h' x=h x)) :
    Filter.NeBot (hardBasis FP).filter := by
  constructor
  intro h
  have he : (∅ : Set Word) ∈ (hardBasis FP).filter := by rw [h]; exact Filter.mem_bot
  obtain ⟨E,⟨n,l,hl,rfl⟩,hsub⟩ := ((hardBasis FP).mem_filter_iff).mp he
  obtain ⟨x,hx,hw,hf⟩:=hard_portfolio_unbounded V FP dummy noSolver portfolioFP hardwire l hl n
  exact hsub (show x∈hardSlice n l from ⟨hx,hw,hf⟩)

theorem actual_hard_anchor (dummy : Word)
    (noSolver : NoUniformSearch V FP)
    (portfolioFP : ∀ l, (∀ h∈l,FP h) → FP (runPortfolio V dummy l))
    (hardwire : ∀ h : Word → Word,∀ n : Nat,FP h →
      ∃ h',FP h' ∧
       (∀ x,x.length≤n → (∃ w,V x w=true) → V x (h' x)=true) ∧
       (∀ x,n<x.length → h' x=h x)) :
    ∃ U : Ultrafilter Word,
      (∀ n,{x | n < x.length} ∈ (U : Filter Word)) ∧
      {x | ∃ w,V x w = true} ∈ (U : Filter Word) ∧
      ConePackedFilter.neg U FP id := by
  let A := hardBasis FP
  obtain ⟨U,hU⟩ := Filter.exists_ultrafilter_iff.mpr
    (hardBasis_neBot FP dummy noSolver portfolioFP hardwire)
  refine ⟨U,?_,?_,?_⟩
  · intro n
    apply hU
    exact Filter.mem_of_superset (A.mem_filter_of_mem (show hardSlice n [] ∈ A from
      ⟨n,[],by simp,rfl⟩)) (fun _ h => h.1)
  · apply hU
    exact Filter.mem_of_superset (A.mem_filter_of_mem (show hardSlice 0 [] ∈ A from
      ⟨0,[],by simp,rfl⟩)) (fun _ h => h.2.1)
  · intro t ht
    apply hU
    apply Filter.mem_of_superset (A.mem_filter_of_mem (show hardSlice 0 [t] ∈ A from
      ⟨0,[t],by simpa using ht,rfl⟩))
    intro x hx
    cases hv : V x (t x)
    · exact hv
    · exact False.elim (hx.2.2 t (by simp) hv)

#print axioms hardBasis_neBot
#print axioms actual_hard_anchor
end ATG.PaperII.HardAnchor1072
