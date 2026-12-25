import PaperIIIGraphHall
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def deleteListFormula : Formula :=
  (PaperI.NativeFormula.or
    (PaperI.NativeFormula.and (lt (free 0) (free 2)) (atRow (free 3) (free 0) (free 1) 0))
    (PaperI.NativeFormula.and (le (free 2) (free 0)) (atRow (free 3) (succ (free 0)) (free 1) 0))) 0

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

omit F B S in
theorem delete_list_sem (i r d m : M.Num) (U : M.Str) :
    Eval M (rectEnv i r (pairEnv d m)) (fun _=>U) deleteListFormula↔
    (strict M i d∧row M m i r U)∨(M.le d i∧row M m (suc M i) r U) := Iff.rfl

theorem delete_ordered_row {m k d : M.Num} {U : M.Str}
    (hU:Ordered M m (suc M k) U) :
    ∃ V : M.Str,Ordered M m k V∧
      ∀ i r,strict M i k→strict M r m→
      (row M m i r V↔(strict M i d∧row M m i r U)∨(M.le d i∧row M m (suc M i) r U)) := by
  obtain ⟨V,hL,hRows⟩:=rect_emit F B S k m (pairEnv d m) (fun _=>U) deleteListFormula
  have hEq : ∀ i r,strict M i k→strict M r m→
      (row M m i r V↔(strict M i d∧row M m i r U)∨(M.le d i∧row M m (suc M i) r U)) :=
    fun i r hi hr=>(hRows i r hi hr).trans (delete_list_sem _ _ _ _ _)
  refine ⟨V,⟨hL,?_,?_⟩,hEq⟩
  · intro i hi
    have hI:strict M i (suc M k):=(F.B11 _ _).mp hi.1
    have hN:strict M (suc M i) (suc M k):=(F.B11 _ _).mp (suc_le_of_strict F _ _ hi)
    by_cases hid:strict M i d
    · obtain ⟨r,hr,hR,hUni⟩:=hU.2.1 _ hI
      refine ⟨r,hr,(hEq _ _ hi hr).mpr (Or.inl ⟨hid,hR⟩),?_⟩
      intro v hv hV
      rcases (hEq _ _ hi hv).mp hV with ⟨_,h⟩|⟨hd,_⟩
      · exact hUni _ hv h
      · exact False.elim (hid.2 (F.B7 _ _ hid.1 hd))
    · have hdi:M.le d i:=by
        rcases F.B10 d i with h|h
        · exact h
        · by_cases he:i=d
          · exact he ▸ le_refl F _
          · exact False.elim (hid ⟨h,he⟩)
      obtain ⟨r,hr,hR,hUni⟩:=hU.2.1 _ hN
      refine ⟨r,hr,(hEq _ _ hi hr).mpr (Or.inr ⟨hdi,hR⟩),?_⟩
      intro v hv hV
      rcases (hEq _ _ hi hv).mp hV with ⟨h,_⟩|⟨_,h⟩
      · exact False.elim (hid h)
      · exact hUni _ hv h
  · intro i j u v hi hj hij hu hv hI hJ
    have hI':strict M i (suc M k):=(F.B11 _ _).mp hi.1
    have hJ':strict M j (suc M k):=(F.B11 _ _).mp hj.1
    have hNI:strict M (suc M i) (suc M k):=(F.B11 _ _).mp (suc_le_of_strict F _ _ hi)
    have hNJ:strict M (suc M j) (suc M k):=(F.B11 _ _).mp (suc_le_of_strict F _ _ hj)
    rcases (hEq _ _ hi hu).mp hI with ⟨hid,hU'⟩|⟨hdi,hU'⟩
    · rcases (hEq _ _ hj hv).mp hJ with ⟨_,hV'⟩|⟨_,hV'⟩
      · exact hU.2.2 _ _ _ _ hI' hJ' hij hu hv hU' hV'
      · exact hU.2.2 _ _ _ _ hI' hNJ (strict_le_trans F B S _ _ _ hij (F.B8 _ _)) hu hv hU' hV'
    · rcases (hEq _ _ hj hv).mp hJ with ⟨hjd,hV'⟩|⟨_,hV'⟩
      · exact False.elim (hij.2 (F.B7 _ _ hij.1 (le_trans F B S _ _ _ hjd.1 hdi)))
      · exact hU.2.2 _ _ _ _ hNI hNJ ⟨suc_le_suc F _ _ hij.1,fun he=>hij.2 (F.B2 _ _ he)⟩ hu hv hU' hV'

theorem ordered_equal_members {m k : M.Num} {U W : M.Str}
    (hU:Ordered M m k U) (hW:Ordered M m k W) (hIn:OrderedIn M m k k U W) :
    OrderedIn M m k k W U := by
  intro u hu hU'
  by_contra hBad
  obtain ⟨d,hd,hD⟩:=hU'
  have hk:k≠M.zero:=fun he=>hd.2 (F.B7 _ _ (he ▸ hd.1) (by rw [he];exact F.B9 _))
  obtain ⟨k',hk',he⟩:=F.B12 k hk
  rw [←he] at hU hW hIn hd hBad
  obtain ⟨V,hV,hEq⟩:=delete_ordered_row F B S (d:=d) hW
  have hNew:OrderedIn M m (suc M k') k' U V := by
    intro r hr hR
    obtain ⟨j,hj,hJ⟩:=hIn r hr hR
    have hjd:j≠d:=by
      intro he'
      subst j
      have hEq':=oneHot_equal (hW.2.1 _ hd) hr hu hJ hD
      exact hBad (hEq' ▸ hR)
    by_cases hlt:strict M j d
    · have hj':strict M j k':=strict_le_trans F B S _ _ _ hlt ((F.B11 _ _).mpr hd)
      exact ⟨j,hj',(hEq _ _ hj' hr).mpr (Or.inl ⟨hlt,hJ⟩)⟩
    · have hgt:strict M d j:=⟨(F.B10 d j).resolve_right (fun H=>hlt ⟨H,hjd⟩),Ne.symm hjd⟩
      have hz:j≠M.zero:=fun e=>hgt.2 (F.B7 _ _ (e ▸ hgt.1) (by rw [e];exact F.B9 _))
      obtain ⟨i,hi,he'⟩:=F.B12 j hz
      have hiK:strict M i k':=by
        have h:= (F.B11 _ _).mpr hj
        rw [←he'] at h
        exact ⟨le_trans F B S _ _ _ (F.B8 _ _) h,fun e=>not_suc_le_self F _ (e ▸ h)⟩
      have hdi:M.le d i:=(F.B11 _ _).mpr (he' ▸ hgt)
      exact ⟨i,hiK,(hEq _ _ hiK hr).mpr (Or.inr ⟨hdi,he' ▸ hJ⟩)⟩
  exact not_suc_le_self F _ (ordered_in_length F B S hU hV hNew)

def identityListFormula : Formula := eq (free 0) (free 1) 0

theorem ordered_identity (m k : M.Num) (hk:M.le k m) :
    ∃ U : M.Str,Ordered M m k U∧∀ u,strict M u m→ (Member M m k u U↔strict M u k) := by
  obtain ⟨U,hL,hRows⟩:=rect_emit F B S k m (fun _=>M.zero) S identityListFormula
  have hEq:∀ i u,strict M i k→strict M u m→(row M m i u U↔i=u):=
    fun i u hi hu=>hRows _ _ hi hu
  refine ⟨U,⟨hL,?_,?_⟩,?_⟩
  · intro i hi
    have hiM:=strict_le_trans F B S _ _ _ hi hk
    exact ⟨i,hiM,(hEq _ _ hi hiM).mpr rfl,fun u hu hU=>((hEq _ _ hi hu).mp hU).symm⟩
  · intro i j u v hi hj hij hu hv hI hJ
    rw [←(hEq _ _ hi hu).mp hI,←(hEq _ _ hj hv).mp hJ]
    exact hij
  · intro u hu
    constructor
    · rintro ⟨i,hi,hI⟩
      exact ((hEq _ _ hi hu).mp hI) ▸ hi
    · intro hi
      exact ⟨u,hi,(hEq _ _ hi hu).mpr rfl⟩

#print axioms delete_list_sem
#print axioms delete_ordered_row
#print axioms ordered_equal_members
#print axioms ordered_identity
end
end PaperIII.GraphCert
