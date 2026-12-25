import PaperIPumpingAncestorIndex1076

namespace ATG.PaperIPumpingBoundary1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.RelDFA ATGPaperIIICNBarePow ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingParent1075 ATG.PaperIPumpingAncestry1075 ATG.PaperIPumpingAncestorSpan1075
open ATG.PaperIPumpingPartition1075 ATG.PaperIPumpingLaminar1076
open ATG.PaperIPumpingAncestorStrict1076 ATG.PaperIPumpingAncestorIndex1076

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (S : SEnv M)
include F HV S
variable {q n N : M.Num} {P W T B : M.Str} (HC : Check M q n N P W T B)
include HC

theorem inside_visits (R : RUN M) (a j lo hi h : M.Num) (D A : M.Str)
    (ha : strict M a N) (hj : strict M j N) (hah : M.le a h) (hjh : M.le j h)
    (hS : Span M (capM M q n N) P a lo hi)
    (hG : ∀ x v,strict M x N  →  strict M v N  → 
      (row M N x v D ↔ Parent M (capM M q n N) P x v))
    (HR : RunI M N j h D D A (fun _=>False)) :
    Inside M (capM M q n N) P lo hi j ↔ Visits M N h A a := by
  constructor
  · rintro ⟨i,k,hjSpan,hlo,hhi⟩
    obtain ⟨D',A',hG',HR'⟩ := parent_run F HV S HC R a h ha
    exact contains_visits F HV S HC j a i k lo hi h D D' A A' hj ha hjh hah hjSpan hS ⟨hlo,hhi⟩ hG hG' HR HR'
  · rintro ⟨t,ht,hAt⟩
    obtain ⟨i,k,hjSpan,_,_⟩ := span_exists F HV S HC hj
    have hC := ancestor_span_contains F HV S HC j h i k D A hj hjSpan hG HR t ht a ha hAt lo hi hS
    exact ⟨i,k,hjSpan,hC⟩

theorem inside_index (R : RUN M) (a j lo hi : M.Num)
    (ha : strict M a N) (hj : strict M j N) (hS : Span M (capM M q n N) P a lo hi)
    (hI : Inside M (capM M q n N) P lo hi j) : M.le a j := by
  obtain ⟨D,A,hG,HR⟩ := parent_run F HV S HC R j N hj
  have hv := (inside_visits F HV S HC R a j lo hi N D A ha hj ha.1 hj.1 hS hG HR).mp hI
  exact parent_run_index F HV S HC j N a D A hj ha hG HR hv

theorem parent_span_outside_self (a v lo hi : M.Num) (ha : strict M a N) (ha0 : a≠M.zero)
    (hS : Span M (capM M q n N) P a lo hi)
    (hP : Parent M (capM M q n N) P a v) :
    Outside M (capM M q n N) P lo hi v := by
  rintro ⟨i,k,hV,hlo,hhi⟩
  have hPar := parent_contains F HV S HC a v lo hi i k ha ha0 hP hS hV
  rcases hPar.2.2 with h|h
  · exact h.2 (F.B7 _ _ h.1 hlo)
  · exact h.2 (F.B7 _ _ h.1 hhi)

theorem boundary_unique (R : RUN M) (a j v lo hi : M.Num)
    (ha : strict M a N) (hj : strict M j N) (hj0 : j≠M.zero)
    (hS : Span M (capM M q n N) P a lo hi)
    (hP : Parent M (capM M q n N) P j v)
    (hI : Inside M (capM M q n N) P lo hi j)
    (hO : Outside M (capM M q n N) P lo hi v) : j=a := by
  have hv := (parent_nonroot F HV S HC j v hj hj0 hP).1
  have hvN := strict_le_trans F HV S _ _ _ hv hj.1
  obtain ⟨i,k,hJ,hlo,hhi⟩ := hI
  obtain ⟨i',k',hV,_,_⟩ := span_exists F HV S HC hvN
  have hParent := parent_contains F HV S HC j v i k i' k' hj hj0 hP hJ hV
  have hJK := (span_valid F HV S HC hj hJ).1
  have hOv1 : strict M lo k' := strict_le_trans F HV S _ _ _
    (le_strict_trans F HV S _ _ _ hlo hJK) hParent.2.1
  have hOv2 : strict M i' hi := strict_le_trans F HV S _ _ _
    (le_strict_trans F HV S _ _ _ hParent.1 hJK) hhi
  have hlam := laminar F HV S HC R a v lo hi i' k' ha hvN hS hV
  have hAC : M.le i' lo ∧ M.le hi k' := by
    rcases hlam with h|h|h|h
    · exact False.elim (hOv2.2 (F.B7 _ _ hOv2.1 h))
    · exact False.elim (hOv1.2 (F.B7 _ _ hOv1.1 h))
    · exact False.elim (hO ⟨i',k',hV,h.1,h.2⟩)
    · exact h
  have hva : M.le v a := inside_index F HV S HC R v a i' k' hvN ha hV ⟨lo,hi,hS,hAC⟩
  obtain ⟨D,A,hG,HR⟩ := parent_run F HV S HC R j N hj
  obtain ⟨t,ht,hAt⟩ := (inside_visits F HV S HC R a j lo hi N D A ha hj ha.1 hj.1 hS hG HR).mp ⟨i,k,hJ,hlo,hhi⟩
  by_cases ht0 : t=M.zero
  · obtain ⟨u,hu,hU,huniq⟩ := HR.2.2.1 M.zero (F.B9 _)
    exact ((huniq a ha (ht0 ▸ hAt)).trans (huniq j hj HR.2.1).symm).symm
  exfalso
  have htpos : strict M M.zero t := ⟨F.B9 _,Ne.symm ht0⟩
  have ht1 := one_le_positive F HV S _ htpos
  have h1N := le_trans F HV S _ _ _ ht1 ht
  have hZeroN := strict_le_trans F HV S _ _ _ (one_positive F HV S) h1N
  obtain ⟨u,hu,hU,_⟩ := HR.2.2.1 M.one h1N
  have huP := (hG j u hj hu).mp ((HR.2.2.2 M.zero hZeroN j hj u hu HR.2.1
    (by rw [suc,zero_add F HV S]; exact hU)).2 (fun a=>a))
  have hue := parent_unique F HV S HC j u v hj huP hP
  subst u
  have hav := parent_run_monotone F HV S HC j N M.one v D A hvN h1N hU hG HR t ht1 ht a ha hAt
  have he := F.B7 _ _ hva hav
  exact hO ⟨lo,hi,he.symm ▸ hS,le_refl F _,le_refl F _⟩

/-- Exact old-edge classifier for the nested outside/context/inner masks. -/
theorem partition_routing (R : RUN M) (a b j v lo hi lo' hi' : M.Num)
    (ha : strict M a N) (hb : strict M b N) (hj : strict M j N) (hj0 : j≠M.zero)
    (hA : Span M (capM M q n N) P a lo hi) (hB : Span M (capM M q n N) P b lo' hi')
    (hNested : M.le lo lo'∧M.le hi' hi) (hne : a≠b)
    (hP : Parent M (capM M q n N) P j v) :
    (Outside M (capM M q n N) P lo hi v  → 
       ((j=a∧Inside M (capM M q n N) P lo hi j)∨Outside M (capM M q n N) P lo hi j)) ∧
    (Middle M (capM M q n N) P lo hi lo' hi' v  → 
       ((j=b∧Inside M (capM M q n N) P lo' hi' j)∨Middle M (capM M q n N) P lo hi lo' hi' j)) ∧
    (Inside M (capM M q n N) P lo' hi' v → Inside M (capM M q n N) P lo' hi' j) := by
  refine ⟨?_,?_,?_⟩
  · intro hO
    by_cases hI : Inside M (capM M q n N) P lo hi j
    · exact Or.inl ⟨boundary_unique F HV S HC R a j v lo hi ha hj hj0 hA hP hI hO,hI⟩
    · exact Or.inr hI
  · intro hMid
    have hOutI := child_inside F HV S HC lo hi j v hj hj0 hP hMid.1
    by_cases hI : Inside M (capM M q n N) P lo' hi' j
    · exact Or.inl ⟨boundary_unique F HV S HC R b j v lo' hi' hb hj hj0 hB hP hI hMid.2,hI⟩
    · exact Or.inr ⟨hOutI,hI⟩
  · exact child_inside F HV S HC lo' hi' j v hj hj0 hP

#print axioms inside_visits
#print axioms inside_index
#print axioms parent_span_outside_self
#print axioms boundary_unique
#print axioms partition_routing
end ATG.PaperIPumpingBoundary1076
