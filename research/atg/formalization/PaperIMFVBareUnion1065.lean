import PaperIMFVFixedHierarchy
import PaperIHardProperUnion

/-! Exact literal MFV transfer to the whole bare proper rational union,
rather than only separately fixed stages. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.OrdinaryInterpreterTransfer PaperI.HardNative
open ATG.GuardedSubpowerDiagonal PaperI.AdviceTheory

theorem bare_subset_prime (p:Nat)(z:FullFormula)
    (hz:bareProperUnion z):anchoredProperUnion p z:=by
  rcases hz with hv|⟨a,d,ha,hd,rfl⟩
  · exact Or.inl (Or.inl hv)
  · exact Or.inr ⟨a,d,ha,hd,rfl⟩

theorem mfv_bare_union_independent:MFVIndependent bareProperUnion:=by
  letI:Fact (Nat.Prime 2):=⟨by decide⟩
  have h:=mfv_anchored_union_independent 2
  exact ⟨⟨fun r=>h.1.1 (derives_mono (bare_subset_prime 2) r),
    fun r=>h.1.2 (derives_mono (bare_subset_prime 2) r)⟩,
    ⟨fun r=>h.2.1 (derives_mono (bare_subset_prime 2) r),
    fun r=>h.2.2 (derives_mono (bare_subset_prime 2) r)⟩⟩

theorem fixed_mfv_bare_union_independent (d:Nat)(hd:2≤d):
    FixedMFVIndependent bareProperUnion d:=by
  letI:Fact (Nat.Prime 2):=⟨by decide⟩
  have h:=fixed_mfv_anchored_union_independent 2 d hd
  exact ⟨fun r=>h.1 (derives_mono (bare_subset_prime 2) r),
    fun r=>h.2 (derives_mono (bare_subset_prime 2) r)⟩

#print axioms bare_subset_prime
#print axioms mfv_bare_union_independent
#print axioms fixed_mfv_bare_union_independent
end PaperI.MFV
