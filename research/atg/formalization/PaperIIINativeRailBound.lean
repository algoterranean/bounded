import PaperIIINativePhysicalCover
import PaperIIINativeIteration

namespace ATGPaperIIINativeRailBound
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFIteration ATGPaperIIINativeSelectorEdge ATGPaperIIINativeSelectorEdgeSound
open ATGPaperIIINativePlan ATGPaperIIINativeFieldFormula ATGPaperIIINativeAllEdge ATGPaperIIINativeAllDNF
open ATGPaperIIINativeWidth ATGPaperIIINativeRawWidth ATGPaperIIINativeIteration ATGPaperIIINativePhysicalLayout
open ATG.GuardedResourcePrograms hiding pairM

theorem req_physical_inside (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q n T z : M.Num) (F : M.Str) (S : Selector M)
    (hs : StaticSelected M q n T z F S) (x : M.Num) (b : Prop)
    (hr : Req M q n T S x b) : strict M x (rowSizeM M q n T) := by
  let BF:=basic_facts M HV s
  obtain ⟨hc,hh,_,h0T,_,h1T,_,hlT,_,_,_,_⟩ := hs
  have hcell0 (t j : M.Num) (ht : M.le t M.one) (hj : M.le j T) :
      strict M (cellCol M q n T t j) (rowSizeM M q n T) := by
    have H:=field_inside BF HV s q n T (.cell t j M.zero) ⟨ht,hj,BF.B9 _⟩
    simpa only [addr,BF.B3] using H
  have hcell1 (t j : M.Num) (ht : M.le t M.one) (hj : M.le j T) :
      strict M (suc M (cellCol M q n T t j)) (rowSizeM M q n T) := by
    have H:=field_inside BF HV s q n T (.cell t j M.one) ⟨ht,hj,le_refl BF _⟩
    exact H
  rcases hr with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩
  · exact field_inside BF HV s q n T (.state S.c) hc
  · exact field_inside BF HV s q n T (.input S.h) hh
  · exact field_inside BF HV s q n T (.head M.zero S.h0) ⟨BF.B9 _,h0T⟩
  · exact field_inside BF HV s q n T (.head M.one S.h1) ⟨le_refl BF _,h1T⟩
  · exact field_inside BF HV s q n T (.outLen S.l) hlT
  · exact hcell0 _ _ (BF.B9 _) h0T
  · exact hcell1 _ _ (BF.B9 _) h0T
  · exact hcell0 _ _ (le_refl BF _) h1T
  · exact hcell1 _ _ (le_refl BF _) h1T

theorem native_clause_conjunction_local (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) (z extra : M.Num) (S : Selector M)
    (hS : SelectorBound M (n 5) S) (he : M.le extra (n 0))
    (P : M.Num→Prop) (Y : M.Num→Prop)
    (rails : ∀ x p,M.le p M.one→Req M (n 2) (n 3) (n 4) S x (p=M.zero)→(Y (literalKey M x p) ↔ (P x ↔ p=M.zero)))
    (bound : ∀ x p,M.le p M.one→Req M (n 2) (n 3) (n 4) S x (p=M.zero)→
      M.le x (n 0) ∧ strict M (literalKey M x p) (n 0)) :
    (∀ u,strict M u (n 0)→Edge M nativeSelectorAnd n s z u (clauseKey M S extra)→Y u) ↔
    (∀ x b,Req M (n 2) (n 3) (n 4) S x b→(P x ↔ b)) ∧
      (∀ u,strict M u (n 0)→extra=suc M u→Y u) := by
  classical
  let BF:=basic_facts M HV s
  have hone : M.one≠M.zero := by rw [← nv_one BF HV s]; exact nv_ne BF 1 0 (by decide)
  constructor
  · intro H
    refine ⟨?_,?_⟩
    · intro x b hreq
      by_cases hb:b
      · have hEq : b=(M.zero=M.zero) := propext (by simp [hb])
        rw [hEq] at hreq
        have hp : M.le M.zero M.one := BF.B9 _
        obtain ⟨hx,hu⟩ := bound x M.zero hp hreq
        have hEdge := (native_edge_at_descriptor M HV n s z _ extra S hS he).mpr (Or.inl ⟨x,hx,M.zero,hp,rfl,hreq⟩)
        exact (rails x M.zero hp hreq).mp (H _ hu hEdge) |>.trans (Iff.of_eq hEq.symm)
      · have hEq : b=(M.one=M.zero) := propext (by simp [hb,hone])
        rw [hEq] at hreq
        have hp := le_refl BF M.one
        obtain ⟨hx,hu⟩ := bound x M.one hp hreq
        have hEdge := (native_edge_at_descriptor M HV n s z _ extra S hS he).mpr (Or.inl ⟨x,hx,M.one,hp,rfl,hreq⟩)
        exact (rails x M.one hp hreq).mp (H _ hu hEdge) |>.trans (Iff.of_eq hEq.symm)
    · intro u hu he'
      exact H u hu ((native_edge_at_descriptor M HV n s z u extra S hS he).mpr (Or.inr he'))
  · rintro ⟨H,Hextra⟩ u hu hEdge
    rcases (native_edge_at_descriptor M HV n s z u extra S hS he).mp hEdge with ⟨x,_,p,hp,heq,hreq⟩|he'
    · rw [heq]
      exact (rails x p hp hreq).mpr (H x (p=M.zero) hreq)
    · exact Hextra u hu he'

theorem native_clause_selected_local (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) (z extra : M.Num) (S : Selector M)
    (hS : SelectorBound M (n 5) S) (he : M.le extra (n 0))
    (P : M.Num→Prop) (Y : M.Num→Prop)
    (rails : ∀ x p,M.le p M.one→Req M (n 2) (n 3) (n 4) S x (p=M.zero)→(Y (literalKey M x p) ↔ (P x ↔ p=M.zero)))
    (bound : ∀ x p,M.le p M.one→Req M (n 2) (n 3) (n 4) S x (p=M.zero)→
      M.le x (n 0) ∧ strict M (literalKey M x p) (n 0))
    (hs : StaticSelected M (n 2) (n 3) (n 4) z (s 0) S) :
    (∀ u,strict M u (n 0)→Edge M nativeSelectorAnd n s z u (clauseKey M S extra)→Y u) ↔
    Selected M (n 2) (n 3) (n 4) z (s 0) P S ∧
      (∀ u,strict M u (n 0)→extra=suc M u→Y u) := by
  rw [native_clause_conjunction_local M HV n s z extra S hS he P Y rails bound,
    selected_dnf M HV s]
  simp [hs]


theorem native_all_bit_DNF_local (M : Model) (HV : Satisfies M V0.Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (n : NEnv M) (s : SEnv M) (z y p : M.Num)
    (hq : n 2=nv M C.q) (hy : M.le y (n 0)) (hp' : M.le p M.one)
    (Old Y : M.Num→Prop)
    (shape : LocalShape M (n 2) (n 3) (n 4) z Old)
    (rails : ∀ x,strict M x (rowSizeM M (n 2) (n 3) (n 4))→∀ p,M.le p M.one→(Y (literalKey M x p) ↔ (Old x ↔ p=M.zero)))
    (bounds : ∀ S,StaticSelected M (n 2) (n 3) (n 4) z (s 0) S→
      SelectorBound M (n 5) S ∧
      (∀ x p,M.le p M.one→Req M (n 2) (n 3) (n 4) S x (p=M.zero)→
        M.le x (n 0) ∧ strict M (literalKey M x p) (n 0)) ∧
      (∀ P extra,PlanFor M C (n 3) S P→FieldPlan M (n 2) (n 3) (n 4) y p extra S P→
        M.le extra (n 0) ∧ strict M (clauseKey M S extra) (n 0))) :
    ∃ S P,Selected M (n 2) (n 3) (n 4) z (s 0) Old S ∧ PlanFor M C (n 3) S P ∧
      ((∃ clause,strict M clause (n 0) ∧ Edge M (nativeAllOr C) n s z clause (literalKey M y p) ∧
        ∀ u,strict M u (n 0)→Edge M nativeSelectorAnd n s z u clause→Y u) ↔
       ∃ extra,FieldPlan M (n 2) (n 3) (n 4) y p extra S P ∧ ExtraTruth M (n 0) extra Y) := by
  let BF := basic_facts M HV s
  obtain ⟨S,hS⟩ := selected_exists BF HV s (n 2) (n 3) (n 4) z (s 0) Old shape
  have hs := ((selected_dnf M HV s _ _ _ _ _ S Old).mp hS).1
  have Hs : StaticSelected M (nv M C.q) (n 3) (n 4) z (s 0) S := hq ▸ hs
  obtain ⟨P,hPb,hP,hPU⟩ := plan_total_unique BF HV s E0 C hp (n 3) (n 4) z (s 0) S Hs
  obtain ⟨⟨hd,hw0,hw1,hia,hm0,hm1,hem⟩,hh,h0,h1,hl⟩ := hPb
  have hb : ModelPlanBounds M (n 2) (n 3) z P := by
    refine ⟨?_,hw0,hw1,hia,hm0,hm1,hem,hh,h0,h1,hl⟩
    rw [hq,← nv_suc]
    exact hd
  refine ⟨S,P,hS,hP,?_⟩
  constructor
  · rintro ⟨cl,hcl,ho,hA⟩
    obtain ⟨A,hAb,Q,hQb,y',hy',p',hp',extra,he,hclEq,heq,hsA,hPlan,hF⟩ :=
      (nativeAllOr_sem M C n s z cl (literalKey M y p)).mp ho
    have hPair := pairM_injective BF HV s _ _ _ _ heq
    have hyEq:y=y' := hPair.1
    have hpEq:p=p' := hPair.2
    subst y' p' cl
    obtain ⟨_,bound,_⟩ := bounds A hsA
    obtain ⟨hPicked,hExtra⟩ := (native_clause_selected_local M HV n s z extra A hAb he Old Y (fun x p hp hr=>rails x (req_physical_inside M HV s _ _ _ _ _ A hsA x _ hr) p hp) bound hsA).mp hA
    have heA := selected_unique BF HV s _ _ _ _ _ _ shape A S hPicked hS
    subst A
    have heP := hPU Q hPlan
    subst Q
    exact ⟨extra,hF,(extra_truth_iff M HV s _ _ he Y).mp hExtra⟩
  · rintro ⟨extra,hField,hExtra⟩
    obtain ⟨hSb,bd,fieldbd⟩ := bounds S hs
    obtain ⟨he,hcl⟩ := fieldbd P extra hP hField
    refine ⟨clauseKey M S extra,hcl,?_,?_⟩
    · exact (nativeAllOr_sem M C n s z _ _).mpr
        ⟨S,hSb,P,hb,y,hy,p,hp',extra,he,rfl,rfl,hs,hP,hField⟩
    · exact (native_clause_selected_local M HV n s z extra S hSb he Old Y (fun x p hp hr=>rails x (req_physical_inside M HV s _ _ _ _ _ S hs x _ hr) p hp) bd hs).mpr
        ⟨hS,(extra_truth_iff M HV s _ _ he Y).mpr hExtra⟩


theorem TV0_native_physical_rows (M : Model) (HV : Satisfies M V0.Axiom) (hTV : Satisfies M TV0Axiom)
    (C : Code) (E0 : Bits) (hp : parseMarked .search E0=some C)
    (n T : M.Num) (s : SEnv M) :
    let q:=nv M C.q
    let B:=rawWidth M q n T
    let g:=fullWidth M B
    ∃ W : M.Str,
      (∀ x,M.le x B→∀ p,M.le p M.one→
        (RowBit M W M.zero (literalKey M x p) ↔ (p=M.zero ↔ nativeInitTruth M q n T x))) ∧
      ∀ z,M.le z T→∀ y,M.le y B→∀ p,M.le p M.one→
        ∀ Old : M.Num→Prop,LocalShape M q n T z Old→
        (∀ x,strict M x (rowSizeM M q n T)→∀ p,M.le p M.one→(RowBit M W z (literalKey M x p) ↔ (Old x ↔ p=M.zero)))→
        ∃ S P,Selected M q n T z (s 0) Old S ∧ PlanFor M C n S P ∧
          (RowBit M W (suc M z) (literalKey M y p) ↔
            ∃ extra,FieldPlan M q n T y p extra S P ∧ ExtraTruth M g extra (RowBit M W z)) := by
  let BF:=basic_facts M HV s
  let q:=nv M C.q
  let B:=rawWidth M q n T
  let g:=fullWidth M B
  let ns:=nativeEnv q n T
  have h3 : M.le (nv M 3) B := sumM_bound BF HV s _ _ (by simp [rawBounds])
  have hOne : M.le M.one B := by
    rw [← nv_one BF HV s]; exact le_trans BF HV s _ _ _ (nv_le BF 1 3 (by decide)) h3
  obtain ⟨W,hI,hD⟩ := actual_DNF_iteration M HV hTV nativeSelectorAnd (nativeAllOr C) nativeInit ns s
  refine ⟨W,?_,?_⟩
  · intro x hx p hp
    have hRail := rail_width BF HV s B x p hx (le_trans BF HV s _ _ _ hp hOne)
    rw [hI _ hRail,nativeInit_sem]
    constructor
    · rintro ⟨x',hx',p',hp',heq,h⟩
      obtain ⟨e1,e2⟩ := pairM_injective BF HV s _ _ _ _ heq
      subst x' p'; exact h
    · intro h
      exact ⟨x,hx,p,hp,rfl,h⟩
  · intro z hz y hy p hp' Old hShape hRails
    have hPair := rail_width BF HV s B y p hy (le_trans BF HV s _ _ _ hp' hOne)
    obtain ⟨S,P,hS,hP,H⟩ := native_all_bit_DNF_local M HV C E0 hp ns s z y p rfl
      (le_trans BF HV s _ _ _ hy (raw_width BF HV s B)) hp' Old (RowBit M W z) hShape hRails
      (full_native_width BF HV s q n T z y p (s 0) C hy hp')
    refine ⟨S,P,hS,hP,?_⟩
    exact (hD z hz _ hPair).trans H


end ATGPaperIIINativeRailBound
#print axioms ATGPaperIIINativeRailBound.req_physical_inside
#print axioms ATGPaperIIINativeRailBound.native_clause_conjunction_local
#print axioms ATGPaperIIINativeRailBound.native_clause_selected_local
#print axioms ATGPaperIIINativeRailBound.native_all_bit_DNF_local
#print axioms ATGPaperIIINativeRailBound.TV0_native_physical_rows
