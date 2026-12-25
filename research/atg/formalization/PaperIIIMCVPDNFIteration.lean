import PaperIIIMCVPDNFWires

namespace ATGPaperIIIMCVPDNFIteration
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open PaperI.NativeFormula ATG.GuardedResourcePrograms ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFWires

def RowBit (M : Model) (Y : M.Str) (z x : M.Num) : Prop :=
  M.bit (pairM M (evenM M z) x) Y

/-- Exact alternating layered DNF row iteration at all model times.
    The existential/forall transition is a fixed bounded formula with
    independent edge formulas in the original parameters, not a truth oracle.
    The old row and clause index spaces may be padded to the same g.
    A dual-rail transition can use a positive wire for either literal. -/
theorem actual_DNF_iteration (M : Model) (HV : Satisfies M V0.Axiom) (hTV : Satisfies M TV0Axiom)
    (A O I : Formula) (n : NEnv M) (s : SEnv M) :
    ∃ Y : M.Str,
      (∀ x,strict M x (n 0)→(RowBit M Y M.zero x ↔ Eval M (push x n) s I)) ∧
      ∀ z,M.le z (n 1)→∀ x,strict M x (n 0)→
        (RowBit M Y (suc M z) x ↔ ∃ c,strict M c (n 0) ∧ Edge M O n s z c x ∧
          ∀ u,strict M u (n 0)→Edge M A n s z u c→RowBit M Y z u) := by
  let BF := basic_facts M HV s
  obtain ⟨E,hE⟩ := edge_word BF HV s A O n
  obtain ⟨G,hG⟩ := gate_word BF HV s n
  obtain ⟨IW,hL,hI⟩ := comprehension_of_satisfies M HV I n s (n 0)
  let depth := evenM M (suc M (n 1))
  let ns := pairEnv (n 0) depth
  let ss := fun j=>if j=0 then E else if j=1 then G else IW
  obtain ⟨Y,hY⟩ := hTV MCVP (Or.inr rfl) ns ss
  have hv := (mcvpView_exact M ns (push Y ss)).mp hY
  change MCVPView M (n 0) depth E G IW Y at hv
  have oddBound (z : M.Num) (hz : M.le z (n 1)) : strict M (oddM M z) depth := by
    unfold depth
    rw [← odd_next BF HV s]
    exact (BF.B11 _ _).mp (odd_mono BF HV s z (n 1) hz)
  have evenBound (z : M.Num) (hz : M.le z (n 1)) : strict M (evenM M z) depth :=
    le_strict_trans BF HV s _ _ _ (le_suc BF _ _ (le_refl BF _)) (oddBound z hz)
  have e0 : evenM M M.zero=M.zero := zero_mul BF HV s _
  refine ⟨Y,?_,?_⟩
  · intro x hx
    unfold RowBit
    rw [e0]
    exact ((hv x hx _ (oddBound M.zero (BF.B9 _))).1).trans (hI x hx)
  · intro z hz x hx
    have Hmid (c : M.Num) (hc : strict M c (n 0)) :
        M.bit (pairM M (oddM M z) c) Y ↔
          ∀ u,strict M u (n 0)→Edge M A n s z u c→RowBit M Y z u := by
      have H := (hv c hc _ (evenBound z hz)).2
      change (M.bit (pairM M (oddM M z) c) Y ↔ _) at H
      rw [H]
      constructor
      · rintro (hA|hO)
        · intro u hu hEdge
          exact hA.2 u hu (((hE z hz u hu c hc).1).mpr hEdge)
        · exact False.elim (hO.1 (hG z hz c hc).1)
      · intro h
        exact Or.inl ⟨(hG z hz c hc).1,
          fun u hu he=>h u hu (((hE z hz u hu c hc).1).mp he)⟩
    have H := (hv x hx _ (oddBound z hz)).2
    rw [odd_next BF HV s] at H
    unfold RowBit
    rw [H]
    constructor
    · rintro (hA|hO)
      · exact False.elim ((hG z hz x hx).2 hA.1)
      · obtain ⟨c,hc,he,hy⟩ := hO.2
        exact ⟨c,hc,((hE z hz c hc x hx).2).mp he,(Hmid c hc).mp hy⟩
    · rintro ⟨c,hc,he,hy⟩
      exact Or.inr ⟨(hG z hz x hx).2,c,hc,((hE z hz c hc x hx).2).mpr he,(Hmid c hc).mpr hy⟩

end ATGPaperIIIMCVPDNFIteration
#print axioms ATGPaperIIIMCVPDNFIteration.actual_DNF_iteration
