import PaperIIINativePackedProject

namespace ATGPaperIIINativePackedLocal
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF ATGPaperIIINativePhysicalLayout ATGPaperIIINativeRailBound
open ATGPaperIIINativePlan ATGPaperIIINativeFieldExact ATGPaperIIINativeIteration ATGPaperIIINativeInvariant ATGPaperIIINativePackedProject

theorem shape_transfer (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q n T i : M.Num) (P Q : M.Num→Prop)
    (H : ∀ f,Well M q n T f→(P (addr M q n T f) ↔ Q (addr M q n T f)))
    (hp : LocalShape M q n T i P) : LocalShape M q n T i Q := by
  let BF:=basic_facts M HV s
  obtain ⟨⟨c,hc,hC⟩,⟨h,hh,hH⟩,hW,⟨l,hl,⟨hlT,hL⟩,hOut⟩⟩ := hp
  refine ⟨⟨c,hc,?_⟩,⟨h,hh,?_⟩,?_,⟨l,hl,⟨hlT,?_⟩,?_⟩⟩
  · intro j hj
    rw [zero_add BF HV s]
    have H0 := H (.state j) hj
    change P j ↔ Q j at H0
    exact H0.symm.trans (by simpa [zero_add BF HV s] using hC j hj)
  · intro j hj; exact (H (.input j) hj).symm.trans (hH j hj)
  · intro t ht
    obtain ⟨⟨j,hj,hjT,hJ⟩,hCell⟩ := hW t ht
    have ht' : M.le t M.one := by rw [← nv_one BF HV s]; exact (BF.B11 _ _).mpr ht
    refine ⟨⟨j,hj,hjT,?_⟩,?_⟩
    · intro x hx
      rw [head_add BF HV s]
      have hh := hJ x hx
      rw [head_add BF HV s] at hh
      exact (H (.head t x) ⟨ht',hx⟩).symm.trans hh
    · intro x hx
      obtain ⟨a,ha,hA⟩ := hCell x hx
      have H0 := H (.cell t x M.zero) ⟨ht',hx,BF.B9 _⟩
      have H1 := H (.cell t x M.one) ⟨ht',hx,le_refl BF _⟩
      simp only [addr,BF.B3] at H0
      change (P (suc M (cellCol M q n T t x)) ↔ Q (suc M (cellCol M q n T t x))) at H1
      refine ⟨a,ha,(digit_pair_iff M HV s Q _ _ ha).mpr ?_⟩
      have hOld := (digit_pair_iff M HV s P _ _ ha).mp hA
      exact ⟨H0.symm.trans hOld.1,H1.symm.trans hOld.2⟩
  · intro j hj; exact (H (.outLen j) hj).symm.trans (hL j hj)
  · intro j hj hlj h; exact hOut j hj hlj ((H (.outBit j) hj).mpr h)

theorem selected_transfer (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q n T i : M.Num) (F : M.Str) (P Q : M.Num→Prop) (S : Selector M)
    (H : ∀ c,strict M c (rowSizeM M q n T)→(P c↔Q c))
    (h : Selected M q n T i F P S) : Selected M q n T i F Q S := by
  obtain ⟨hs,hR⟩ := (selected_dnf M HV s q n T i F S P).mp h
  refine (selected_dnf M HV s q n T i F S Q).mpr ⟨hs,?_⟩
  intro x b hr
  exact (H x (req_physical_inside M HV s q n T i F S hs x b hr)).symm.trans (hR x b hr)

theorem fieldTruth_transfer (M : Model) (q n T : M.Num) (S : Selector M) (Plan : Plan M)
    (P Q : M.Num→Prop) (f : Field M) (H : P (addr M q n T f) ↔ Q (addr M q n T f)) :
    FieldTruth M q n T S Plan P f ↔ FieldTruth M q n T S Plan Q f := by
  classical
  cases f <;> simp only [FieldTruth,H]

/-- Produced packed witness satisfies every physical local row assertion
    directly in the actual W, including selected input/work data. -/
theorem TV0_native_packed_local (M : Model) (HV : Satisfies M V0.Axiom) (hTV : Satisfies M TV0Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (n T : M.Num) (F : M.Str) :
    let q:=nv M C.q
    let b:=nv M (width C.q)
    ∃ W,M.length W=suc M (totalM M C.q n T) ∧ M.bit (totalM M C.q n T) W ∧ RankBits M W C.q ∧
      (∀ i,M.le i T→LocalShape M q n T i (RowRead M q b n T W i)) ∧
      (∀ f,Well M q n T f→(RowRead M q b n T W M.zero (addr M q n T f) ↔ nativeInitTruth M q n T (addr M q n T f))) ∧
      ∀ i,strict M i T→∃ S P,Selected M q n T i F (RowRead M q b n T W i) S ∧
        PlanFor M C n S P ∧ PlanBounds M C n i P ∧
        ∀ f,Well M q n T f→(RowRead M q b n T W (suc M i) (addr M q n T f) ↔
          FieldTruth M q n T S P (RowRead M q b n T W i) f) := by
  let s : SEnv M := fun _=>F
  let BF:=basic_facts M HV s
  obtain ⟨Y,W,hL,hMark,hRank,hRow,hShape,hInit,hStep⟩ := TV0_native_packed_rows M HV hTV C E0 hp n T s
  refine ⟨W,hL,hMark,hRank,?_,hInit,?_⟩
  · intro i hi
    exact shape_transfer M HV s _ _ _ _ _ _ (fun f hf=>(hRow i hi _ (field_inside BF HV s _ _ _ f hf)).symm) (hShape i hi)
  · intro i hi
    obtain ⟨S,P,hS,hP,hPb,hF⟩ := hStep i hi
    refine ⟨S,P,selected_transfer M HV s _ _ _ _ _ _ _ S (fun c hc=>(hRow i hi.1 c hc).symm) hS,hP,hPb,?_⟩
    intro f hf
    exact (hF f hf).trans (fieldTruth_transfer M _ _ _ S P _ _ f
      ((hRow i hi.1 _ (field_inside BF HV s _ _ _ f hf)).symm))

end ATGPaperIIINativePackedLocal
#print axioms ATGPaperIIINativePackedLocal.shape_transfer
#print axioms ATGPaperIIINativePackedLocal.selected_transfer
#print axioms ATGPaperIIINativePackedLocal.fieldTruth_transfer
#print axioms ATGPaperIIINativePackedLocal.TV0_native_packed_local
