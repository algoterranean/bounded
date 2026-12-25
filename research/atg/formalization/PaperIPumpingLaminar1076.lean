import PaperIPumpingMeeting1076

namespace ATG.PaperIPumpingLaminar1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.RelDFA ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingParent1075 ATG.PaperIPumpingAncestry1075 ATG.PaperIPumpingAncestorSpan1075
open ATG.PaperIPumpingMeeting1076 ATGPaperIIICNBarePow

def Visits (M : Model) (N h : M.Num) (A : M.Str) (v : M.Num) : Prop :=
  ∃ t,M.le t h ∧ row M N t v A

def Overlap (M : Model) (i k i' k' : M.Num) : Prop :=
  strict M i k' ∧ strict M i' k

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (HC : Check M q n N P W T B)
include HC

theorem siblings_disjoint (u v p i k i' k' : M.Num)
    (hu : strict M u N) (hv : strict M v N) (hup : u≠M.zero) (hvp : v≠M.zero) (hne : u≠v)
    (hU : Parent M (capM M q n N) P u p) (hV : Parent M (capM M q n N) P v p)
    (hSu : Span M (capM M q n N) P u i k) (hSv : Span M (capM M q n N) P v i' k') :
    M.le k i'∨M.le k' i := by
  obtain ⟨hpu,hL⟩ := parent_nonroot F HV S HC u p hu hup hU
  obtain ⟨hpv,hL'⟩ := parent_nonroot F HV S HC v p hv hvp hV
  have hp := strict_le_trans F HV S _ _ _ hpu hu.1
  rcases leaf_or_fork F HV S HC hp with hLeaf|⟨lo,hi,l,r,s,hFork,hpl,hpr,hlr,hLS,hRS,hLP,hRP⟩
  · exact False.elim ((one_positive F HV S).2 (field_unique' F HV S HC hp 6 (by decide) hLeaf hL.1))
  · rcases hL.2 with hU4|hU5 <;> rcases hL'.2 with hV4|hV5
    · exact False.elim (hne (field_unique' F HV S HC hp 4 (by decide) hU4 hV4))
    · have huL := field_unique' F HV S HC hp 4 (by decide) hU4 hFork.2.2.1
      have hvR := field_unique' F HV S HC hp 5 (by decide) hV5 hFork.2.2.2.1
      subst l; subst r
      have hk := field_unique' F HV S HC hu 2 (by decide) hSu.2 hLS.2
      have hi' := field_unique' F HV S HC hv 1 (by decide) hSv.1 hRS.1
      apply Or.inl
      rw [hk,hi']
      exact le_refl F _
    · have huR := field_unique' F HV S HC hp 5 (by decide) hU5 hFork.2.2.2.1
      have hvL := field_unique' F HV S HC hp 4 (by decide) hV4 hFork.2.2.1
      subst l; subst r
      have hk' := field_unique' F HV S HC hv 2 (by decide) hSv.2 hLS.2
      have hi := field_unique' F HV S HC hu 1 (by decide) hSu.1 hRS.1
      apply Or.inr
      rw [hk',hi]
      exact le_refl F _
    · exact False.elim (hne (field_unique' F HV S HC hp 5 (by decide) hU5 hV5))

theorem overlap_visits (u v i k i' k' h : M.Num) (DA DB A B : M.Str)
    (hu : strict M u N) (hv : strict M v N)
    (huh : M.le u h) (hvh : M.le v h)
    (hU : Span M (capM M q n N) P u i k) (hV : Span M (capM M q n N) P v i' k')
    (ho : Overlap M i k i' k')
    (hGA : ∀ j x,strict M j N  →  strict M x N  → 
      (row M N j x DA ↔ Parent M (capM M q n N) P j x))
    (hGB : ∀ j x,strict M j N  →  strict M x N  → 
      (row M N j x DB ↔ Parent M (capM M q n N) P j x))
    (hA : RunI M N u h DA DA A (fun _=>False))
    (hB : RunI M N v h DB DB B (fun _=>False)) :
    Visits M N h A v∨Visits M N h B u := by
  have hA0 := descent_root F HV S HC u h DA A hu huh hGA hA
  have hB0 := descent_root F HV S HC v h DB B hv hvh hGB hB
  have hzN := nodes_positive F HV S HC
  obtain ⟨t,s,p,ht,hs,hp,hAp,hBp,hMinA,hMinB⟩ :=
    first_meeting M HV N h A B ⟨h,le_refl F _,M.zero,hzN,hA0,hB0⟩
  by_cases ht0 : t=M.zero
  · have h0 := hA.2.2.1 M.zero (F.B9 _)
    obtain ⟨c,hc,hC,huniq⟩ := h0
    have hpe : p=u := (huniq p hp (ht0 ▸ hAp)).trans (huniq u hu hA.2.1).symm
    exact Or.inr ⟨s,hs,hpe ▸ hBp⟩
  by_cases hs0 : s=M.zero
  · obtain ⟨c,hc,hC,huniq⟩ := hB.2.2.1 M.zero (F.B9 _)
    have hpe : p=v := (huniq p hp (hs0 ▸ hBp)).trans (huniq v hv hB.2.1).symm
    exact Or.inl ⟨t,ht,hpe ▸ hAp⟩
  exfalso
  obtain ⟨t0,ht0b,hte⟩ := F.B12 t ht0
  obtain ⟨s0,hs0b,hse⟩ := F.B12 s hs0
  have htl : strict M t0 t := hte ▸ (F.B11 _ _).mp (le_refl F _)
  have hsl : strict M s0 s := hse ▸ (F.B11 _ _).mp (le_refl F _)
  have ht0h := strict_le_trans F HV S _ _ _ htl ht
  have hs0h := strict_le_trans F HV S _ _ _ hsl hs
  obtain ⟨x,hx,hAx,_⟩ := hA.2.2.1 t0 ht0h.1
  obtain ⟨y,hy,hBy,_⟩ := hB.2.2.1 s0 hs0h.1
  have hx0 : x≠M.zero := by
    intro he
    exact hMinA t0 htl ⟨h,le_refl F _,M.zero,hzN,he ▸ hAx,hB0⟩
  have hP1 := (hGA x p hx hp).mp ((hA.2.2.2 t0 ht0h x hx p hp hAx (hte.symm ▸ hAp)).2 (fun a=>a))
  have hP2 := (hGB y p hy hp).mp ((hB.2.2.2 s0 hs0h y hy p hp hBy (hse.symm ▸ hBp)).2 (fun a=>a))
  have hy0 : y≠M.zero := by
    intro he
    have hp0 := parent_unique F HV S HC y p M.zero hy hP2 (Or.inl ⟨he,rfl⟩)
    have hEq : y=p := he.trans hp0.symm
    exact hMinB s0 hsl (hEq ▸ hBy)
  have hxy : x≠y := by
    intro he
    exact hMinA t0 htl ⟨s0,hs0h.1,x,hx,hAx,he.symm ▸ hBy⟩
  obtain ⟨a,b,hXS,_,_⟩ := span_exists F HV S HC hx
  obtain ⟨a',b',hYS,_,_⟩ := span_exists F HV S HC hy
  have hXC := ancestor_span_contains F HV S HC u h i k DA A hu hU hGA hA t0 ht0h.1 x hx hAx a b hXS
  have hYC := ancestor_span_contains F HV S HC v h i' k' DB B hv hV hGB hB s0 hs0h.1 y hy hBy a' b' hYS
  rcases siblings_disjoint F HV S HC x y p a b a' b' hx hy hx0 hy0 hxy hP1 hP2 hXS hYS with hd|hd
  · have h1 := le_trans F HV S _ _ _ hXC.2 (le_trans F HV S _ _ _ hd hYC.1)
    exact ho.2.2 (F.B7 _ _ ho.2.1 h1)
  · have h1 := le_trans F HV S _ _ _ hYC.2 (le_trans F HV S _ _ _ hd hXC.1)
    exact ho.1.2 (F.B7 _ _ ho.1.1 h1)

/-- Every two actual positive node spans are disjoint or nested, using
only actual parent runs and bounded earliest-meeting selection. -/
theorem laminar (R : RUN M) (u v i k i' k' : M.Num)
    (hu : strict M u N) (hv : strict M v N)
    (hU : Span M (capM M q n N) P u i k) (hV : Span M (capM M q n N) P v i' k') :
    M.le k i'∨M.le k' i∨(M.le i i'∧M.le k' k)∨(M.le i' i∧M.le k k') := by
  by_cases h1 : M.le k i'
  · exact Or.inl h1
  by_cases h2 : M.le k' i
  · exact Or.inr (Or.inl h2)
  have hlt1 : strict M i k' := ⟨(F.B10 _ _).resolve_right h2,fun e=>h2 (e ▸ le_refl F _)⟩
  have hlt2 : strict M i' k := ⟨(F.B10 _ _).resolve_right h1,fun e=>h1 (e ▸ le_refl F _)⟩
  obtain ⟨DA,A,hGA,hA⟩ := parent_run F HV S HC R u N hu
  obtain ⟨DB,B,hGB,hB⟩ := parent_run F HV S HC R v N hv
  rcases overlap_visits F HV S HC u v i k i' k' N DA DB A B hu hv hu.1 hv.1 hU hV ⟨hlt1,hlt2⟩ hGA hGB hA hB with ⟨t,ht,hAt⟩|⟨t,ht,hBt⟩
  · exact Or.inr (Or.inr (Or.inr (ancestor_span_contains F HV S HC u N i k DA A hu hU hGA hA t ht v hv hAt i' k' hV)))
  · exact Or.inr (Or.inr (Or.inl (ancestor_span_contains F HV S HC v N i' k' DB B hv hV hGB hB t ht u hu hBt i k hU)))

#print axioms siblings_disjoint
#print axioms overlap_visits
#print axioms laminar
end ATG.PaperIPumpingLaminar1076
