import PaperIIIGraphOrderedLists
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def HallCondition (M : Model) (t : M.Num) (E : M.Str) : Prop :=
  ∀ k l U W,Ordered M (suc M t) k U→Ordered M (suc M t) l W→
    (∀ u,strict M u (suc M t)→Member M (suc M t) k u U→strict M u t)→
    (∀ v,strict M v (suc M t)→Member M (suc M t) l v W→v≠M.zero)→
    (∀ u v,strict M u t→strict M M.zero v→M.le v t→Member M (suc M t) k u U→
      row M (suc M t) u v E→Member M (suc M t) l v W)→M.le k l

def replaceListFormula : Formula :=
  (PaperI.NativeFormula.or (PaperI.NativeFormula.and (lt (free 0) (free 2))
    (atRow (free 3) (succ (free 0)) (free 1) 0))
    (PaperI.NativeFormula.and (eq (free 0) (free 2)) (eq (free 1) (free 4)))) 0

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

omit F B S in
theorem replace_list_sem (i r d m v : M.Num) (U : M.Str) :
    Eval M (rectEnv i r (push d (pairEnv m v))) (fun _=>U) replaceListFormula↔
    (strict M i d∧row M m (suc M i) r U)∨(i=d∧r=v) := Iff.rfl

theorem replace_ordered_max {m d a v : M.Num} {U : M.Str}
    (hU:Ordered M m (suc M d) U) (ha:strict M a m) (hA:row M m d a U)
    (hv:strict M v m) (hav:strict M a v) :
    ∃ V : M.Str,Ordered M m (suc M d) V∧
      ∀ i r,strict M i (suc M d)→strict M r m→
      (row M m i r V↔(strict M i d∧row M m (suc M i) r U)∨(i=d∧r=v)) := by
  obtain ⟨V,hL,hRows⟩:=rect_emit F B S (suc M d) m (push d (pairEnv m v)) (fun _=>U) replaceListFormula
  have hEq : ∀ i r,strict M i (suc M d)→strict M r m→
      (row M m i r V↔(strict M i d∧row M m (suc M i) r U)∨(i=d∧r=v)) := by
    intro i r hi hr;exact (hRows i r hi hr).trans (replace_list_sem _ _ _ _ _ _)
  refine ⟨V,⟨hL,?_,?_⟩,hEq⟩
  · intro i hi
    have hi':M.le i d:=(F.B11 _ _).mpr hi
    by_cases he:i=d
    · subst i
      refine ⟨v,hv,(hEq _ _ hi hv).mpr (Or.inr ⟨rfl,rfl⟩),?_⟩
      intro r hr hR
      rcases (hEq _ _ hi hr).mp hR with ⟨h,_⟩|⟨_,h⟩
      · exact False.elim (h.2 rfl)
      · exact h
    · have hiD:strict M i d:=⟨hi',he⟩
      have hn:strict M (suc M i) (suc M d):=(F.B11 _ _).mp (suc_le_of_strict F _ _ hiD)
      obtain ⟨r,hr,hR,hUni⟩:=hU.2.1 _ hn
      refine ⟨r,hr,(hEq _ _ hi hr).mpr (Or.inl ⟨hiD,hR⟩),?_⟩
      intro w hw hW
      rcases (hEq _ _ hi hw).mp hW with ⟨_,h⟩|⟨h,_⟩
      · exact hUni w hw h
      · exact False.elim (he h)
  · intro i j u w hi hj hij hu hw hI hJ
    have hiD : strict M i d := strict_le_trans F B S _ _ _ hij ((F.B11 _ _).mpr hj)
    have hNi:strict M (suc M i) (suc M d):=(F.B11 _ _).mp (suc_le_of_strict F _ _ hiD)
    rcases (hEq _ _ hi hu).mp hI with ⟨_,hU'⟩|⟨h,_⟩
    · rcases (hEq _ _ hj hw).mp hJ with ⟨hjD,hW'⟩|⟨he,he'⟩
      · have hNj:strict M (suc M j) (suc M d):=(F.B11 _ _).mp (suc_le_of_strict F _ _ hjD)
        have hij':strict M (suc M i) (suc M j):=⟨suc_le_suc F _ _ hij.1,fun e=>hij.2 (F.B2 _ _ e)⟩
        exact hU.2.2 _ _ _ _ hNi hNj hij' hu hw hU' hW'
      · subst j;subst w
        have huA:M.le u a := by
          by_cases he:suc M i=d
          · rw [he] at hU'
            have he':=oneHot_equal (hU.2.1 _ ((F.B11 _ _).mp (le_refl F _))) hu ha hU' hA
            exact he' ▸ le_refl F _
          · have hlt:strict M (suc M i) d:=⟨suc_le_of_strict F _ _ hiD,he⟩
            exact (hU.2.2 _ _ _ _ hNi ((F.B11 _ _).mp (le_refl F _)) hlt hu ha hU' hA).1
        exact le_strict_trans F B S _ _ _ huA hav
    · exact False.elim (hiD.2 h)

theorem hall_residue {h n : M.Num} {X E : M.Str}
    (K : ∀ u v,strict M u (size M h n)→strict M v (size M h n)→
      (row M (size M h n) u v E↔MatchRel M h n X u v)) :
    HallCondition M (target M h n) E := by
  intro k l U W hU hW hLeft hRight hNeighbors
  let t:=target M h n
  let m:=size M h n
  by_cases hZero:Member M m k M.zero U
  · obtain ⟨z,hz,hZ⟩:=hZero
    have hk:k≠M.zero:=by intro he;subst k;exact hz.2 (F.B7 _ _ hz.1 (F.B9 _))
    obtain ⟨d,hd,he⟩:=F.B12 k hk
    rw [←he] at hU hLeft hNeighbors hz
    have hd':strict M d (suc M d):=(F.B11 _ _).mp (le_refl F _)
    obtain ⟨a,ha,hA,_⟩:=hU.2.1 d hd'
    have haT:=hLeft a ha ⟨d,hd',hA⟩
    obtain ⟨v,hav,hv,hE⟩:=residue_outgoing F B S h n a X haT
    have hv':strict M v m:=(F.B11 _ _).mp hv
    obtain ⟨V,hV,hVE⟩:=replace_ordered_max F B S hU ha hA hv' hav
    have hIn:OrderedIn M m (suc M d) l V W := by
      intro r hr hM
      obtain ⟨i,hi,hI⟩:=hM
      rcases (hVE i r hi hr).mp hI with ⟨hiD,hU'⟩|⟨_,heR⟩
      · have hNi:strict M (suc M i) (suc M d):=(F.B11 _ _).mp (suc_le_of_strict F _ _ hiD)
        have hrT:=hLeft r hr ⟨_,hNi,hU'⟩
        have hR0:r≠M.zero := by
          intro hEq
          subst r
          -- compare zero row z with successor row; if z nonzero then row zero before z impossible
          have hz0:z=M.zero := by
            by_contra hn
            have hzP:strict M M.zero z:=⟨F.B9 _,Ne.symm hn⟩
            have hz' :strict M M.zero (suc M d):=⟨F.B9 _,(F.B1 _).symm⟩
            obtain ⟨b,hb,hB,_⟩:=hU.2.1 _ hz'
            have hLt:=hU.2.2 _ _ _ _ hz' hz hzP hb hr hB hZ
            exact hLt.2 (F.B7 _ _ hLt.1 (F.B9 _))
          rw [hz0] at hZ
          have hLt:=hU.2.2 _ _ _ _ ⟨F.B9 _,(F.B1 _).symm⟩ hNi ⟨F.B9 _,(F.B1 _).symm⟩ hr hr hZ hU'
          exact hLt.2 rfl
        have hpos:strict M M.zero r:=⟨F.B9 _,Ne.symm hR0⟩
        exact hNeighbors r r hrT hpos hrT.1 ⟨_,hNi,hU'⟩ ((K _ _ hr hr).mpr (Or.inl ⟨hR0,rfl⟩))
      · subst r
        exact hNeighbors a v haT (le_strict_trans F B S _ _ _ (F.B9 _) hav) hv ⟨_,hd',hA⟩
          ((K _ _ ha hv').mpr (Or.inr hE))
    rw [←he]
    exact ordered_in_length F B S hV hW hIn
  · apply ordered_in_length F B S hU hW
    intro r hr hR
    have hrT:=hLeft r hr hR
    have hne:r≠M.zero:=fun he=>hZero (he ▸ hR)
    exact hNeighbors r r hrT ⟨F.B9 _,Ne.symm hne⟩ hrT.1 hR ((K _ _ hr hr).mpr (Or.inl ⟨hne,rfl⟩))

#print axioms replace_list_sem
#print axioms replace_ordered_max
#print axioms hall_residue
end
end PaperIII.GraphCert
