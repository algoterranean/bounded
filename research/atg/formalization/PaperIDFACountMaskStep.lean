import PaperIDFACountMasks
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 3000000

def countZeroFormula : Formula :=
  (all (free 1) fun u=>imp (atRow (succ (free 1)) (free 0) u 0) (eq u zero)) 0

theorem count_zero_sem (M : Model) (h t : M.Num) (C : M.Str) :
    Eval M (push t (fun _=>h)) (fun _=>C) countZeroFormula↔
    ∀ u,M.le u h→ row M (suc M h) t u C→u=M.zero := by
  rfl

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem count_zero_prefix {h L : M.Num} {X C : M.Str} (H:CountRows M h X C)
    (hL:M.le L h) (hZero:∀ i,strict M i L→¬M.bit i X) :
    ∀ t,M.le t L→∀ u,CountAt M h t u C→u=M.zero := by
  intro t ht u hu
  have hP:=bounded_induction F B countZeroFormula (fun _=>h) (fun _=>C) t
    (by
      apply (count_zero_sem M h M.zero C).mpr
      intro v hv hV
      exact count_unique F B S H (F.B9 _) ⟨(F.B11 _ _).mp hv,hV⟩
        ⟨⟨F.B9 _,(F.B1 _).symm⟩,H.2.1⟩)
    (by
      intro i hi hP
      apply (count_zero_sem M h (suc M i) C).mpr
      intro v hv hV
      have hiL:=strict_le_trans F B S _ _ _ hi ht
      have hih:=strict_le_trans F B S _ _ _ hiL hL
      obtain ⟨a,ha⟩:=count_exists F B S H hih.1
      have he: a=M.zero := (count_zero_sem M h i C).mp hP a ((F.B11 _ _).mpr ha.1) ha.2
      exact ((count_step F B S H hih ha ⟨(F.B11 _ _).mp hv,hV⟩).2 (hZero i hiL)).trans he)
  exact (count_zero_sem M h t C).mp hP u ((F.B11 _ _).mpr hu.1) hu.2

theorem mask_end_bound (m a : M.Num) (byRow : Bool) (ha:M.le a (maskCap M m byRow)) :
    M.le (M.mul (suc M a) (maskWidth M m)) (maskLength M m byRow) :=
  mul_mono F B S _ _ _ (suc_le_suc F _ _ ha)

theorem mask_start_bound (m a : M.Num) (byRow : Bool) (ha:M.le a (maskCap M m byRow)) :
    M.le (M.mul a (maskWidth M m)) (maskLength M m byRow) :=
  le_trans F B S _ _ _
    (by rw [suc_mul F B S];exact F.B8 _ _) (mask_end_bound F B S m a byRow ha)

theorem mask_width_bound (m : M.Num) (byRow : Bool) :
    M.le (maskWidth M m) (maskLength M m byRow) := by
  have h:=mask_end_bound F B S m M.zero byRow (F.B9 _)
  rw [suc_mul F B S,zero_mul F B S,zero_add F B S] at h
  exact h

theorem mask_count_first {m : M.Num} {byRow : Bool} {Z X C : M.Str}
    (hm:strict M M.zero m) (H:MaskWord M m byRow Z X)
    (HC:CountRows M (maskLength M m byRow) X C)
    {u v : M.Num}
    (hu:CountAt M (maskLength M m byRow) (M.mul M.zero (maskWidth M m)) u C)
    (hv:CountAt M (maskLength M m byRow) (M.mul (suc M M.zero) (maskWidth M m)) v C) : u=v := by
  rw [zero_mul F B S] at hu
  rw [suc_mul F B S,zero_mul F B S,zero_add F B S] at hv
  exact (count_zero_prefix F B S HC (mask_width_bound F B S m byRow) (mask_zero F B S hm H) _
    (F.B9 _) _ hu).trans
    (count_zero_prefix F B S HC (mask_width_bound F B S m byRow) (mask_zero F B S hm H) _
      (le_refl F _) _ hv).symm

theorem mask_count_next {m a : M.Num} {byRow : Bool} {Z X C : M.Str}
    (hm:strict M M.zero m) (H:MaskWord M m byRow Z X)
    (HC:CountRows M (maskLength M m byRow) X C)
    (ha:strict M a (maskCap M m byRow))
    {u v w : M.Num}
    (hu:CountAt M (maskLength M m byRow) (M.mul a (maskWidth M m)) u C)
    (hv:CountAt M (maskLength M m byRow) (M.mul (suc M a) (maskWidth M m)) v C)
    (hw:CountAt M (maskLength M m byRow) (M.mul (suc M (suc M a)) (maskWidth M m)) w C)
    (Hdelta:∃ d, M.le d (maskWidth M m)∧
      (byRow=true→strict M d (maskWidth M m))∧
      ∀ x,strict M x (maskWidth M m)→
        (x=d→¬M.bit (M.add (M.mul a (maskWidth M m)) x) X∧
          M.bit (M.add (M.mul (suc M a) (maskWidth M m)) x) X)∧
        (x≠d→(M.bit (M.add (M.mul a (maskWidth M m)) x) X↔
          M.bit (M.add (M.mul (suc M a) (maskWidth M m)) x) X))) :
    (M.add w u=M.add v v∧byRow=false)∨M.add w u=suc M (M.add v v) := by
  let L:=maskWidth M m
  let a0:=M.mul a L
  let a1:=M.mul (suc M a) L
  have hA:a1=M.add a0 L := suc_mul F B S _ _
  have hB:M.mul (suc M (suc M a)) L=M.add a1 L := suc_mul F B S _ _
  obtain ⟨d,hd,hRow,hD⟩:=Hdelta
  have hE0:M.le (M.add a0 L) (maskLength M m byRow) := by rw [←hA];exact mask_end_bound F B S _ _ _ ha.1
  have hE1:M.le (M.add a1 L) (maskLength M m byRow) := by rw [←hB];exact mask_end_bound F B S _ _ _ (suc_le_of_strict F _ _ ha)
  have hp:=count_segment_compare F B S HC HC hE0 hE1 hu hv hD L (le_refl F _)
    v w (by rw [←hA];exact hv) (by rw [←hB];exact hw)
  rcases hp with ⟨hle,he⟩|⟨hlt,he⟩
  · refine Or.inl ⟨he,?_⟩
    cases byRow
    · rfl
    · exact False.elim ((hRow rfl).2 (F.B7 _ _ hd hle))
  · exact Or.inr he

theorem row_mask_step {m a : M.Num} {Z X C : M.Str}
    (hm:strict M M.zero m) (HI:Injection M m Z) (H:MaskWord M m true Z X)
    (HC:CountRows M (maskLength M m true) X C) (ha:strict M a (suc M m))
    {u v w : M.Num}
    (hu:CountAt M (maskLength M m true) (M.mul a (maskWidth M m)) u C)
    (hv:CountAt M (maskLength M m true) (M.mul (suc M a) (maskWidth M m)) v C)
    (hw:CountAt M (maskLength M m true) (M.mul (suc M (suc M a)) (maskWidth M m)) w C) :
    M.add w u=suc M (M.add v v) := by
  obtain ⟨i,r,hi,hr,hc,hZ,hU⟩:=row_unique_added F B S HI ha
  have hlt:=rect_inside_general F B S _ _ _ _ hi hr
  have hDelta:=mask_delta_exists F B S hm H ha hi hr hc hZ hU
  rcases mask_count_next F B S hm H HC ha hu hv hw ⟨_,hlt.1,fun _=>hlt,hDelta⟩ with ⟨_,hNo⟩|hE
  · cases hNo
  · exact hE

theorem col_mask_step {m a : M.Num} {Z X C : M.Str}
    (hm:strict M M.zero m) (HI:Injection M m Z) (H:MaskWord M m false Z X)
    (HC:CountRows M (maskLength M m false) X C) (ha:strict M a m)
    {u v w : M.Num}
    (hu:CountAt M (maskLength M m false) (M.mul a (maskWidth M m)) u C)
    (hv:CountAt M (maskLength M m false) (M.mul (suc M a) (maskWidth M m)) v C)
    (hw:CountAt M (maskLength M m false) (M.mul (suc M (suc M a)) (maskWidth M m)) w C) :
    M.le (M.add w u) (suc M (M.add v v)) := by
  have hDelta:∃ d,M.le d (maskWidth M m)∧(false=true→strict M d (maskWidth M m))∧
    ∀ x,strict M x (maskWidth M m)→
      (x=d→¬M.bit (M.add (M.mul a (maskWidth M m)) x) X∧
        M.bit (M.add (M.mul (suc M a) (maskWidth M m)) x) X)∧
      (x≠d→(M.bit (M.add (M.mul a (maskWidth M m)) x) X↔
        M.bit (M.add (M.mul (suc M a) (maskWidth M m)) x) X)) := by
    rcases col_unique_added F B S HI ha with ⟨i,r,hi,hr,hc,hZ,hU⟩|hNo
    · exact ⟨_,(rect_inside_general F B S _ _ _ _ hi hr).1,fun h=>False.elim (Bool.false_ne_true h),
        mask_delta_exists F B S hm H ha hi hr hc hZ hU⟩
    · refine ⟨maskWidth M m,le_refl F _,fun h=>False.elim (Bool.false_ne_true h),?_⟩
      intro x hx
      exact ⟨fun he=>False.elim (hx.2 he),fun _=>mask_delta_empty F B S hm H ha hNo x hx⟩
  rcases mask_count_next F B S hm H HC ha hu hv hw hDelta with ⟨hE,_⟩|hE
  · rw [hE];exact F.B8 _ _
  · rw [hE];exact le_refl F _

#print axioms count_zero_sem
#print axioms count_zero_prefix
#print axioms mask_end_bound
#print axioms mask_start_bound
#print axioms mask_width_bound
#print axioms mask_count_first
#print axioms mask_count_next
#print axioms row_mask_step
#print axioms col_mask_step
end
end PaperI.RelDFA
