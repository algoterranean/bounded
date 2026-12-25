import PaperIDFACountMaskStep
namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
noncomputable section
set_option maxHeartbeats 3500000

def MaskProfile (M : Model) (i u v : M.Num) (byRow : Bool) : Prop :=
  if byRow then v=M.add u i else M.le v (M.add u i)

def maskProfileFormula (byRow : Bool) : Formula :=
  let i:=free 0
  let H:=free 1
  let W:=free 2
  (all H fun u=>all H fun v=>
    imp (NativeFormula.and (atRow (succ H) (mul i W) u 0)
      (atRow (succ H) (mul (succ i) W) v 0))
      (if byRow then eq v (add u i) else le v (add u i))) 0

theorem mask_profile_sem (M : Model) (i H W : M.Num) (C : M.Str) (byRow : Bool) :
    Eval M (push i (pairEnv H W)) (fun _=>C) (maskProfileFormula byRow)↔
    ∀ u v,M.le u H→M.le v H→ row M (suc M H) (M.mul i W) u C→
      row M (suc M H) (M.mul (suc M i) W) v C→MaskProfile M i u v byRow := by
  cases byRow <;> simp only [maskProfileFormula,MaskProfile,if_true,if_false,Bool.false_eq_true,
    all,imp,NativeFormula.and,atRow,addr,free,add,mul,succ,one,eq,le,bit,Eval,evalTerm,push,pairEnv,
    Nat.one_ne_zero,row,suc] <;> grind

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem mask_profiles {m : M.Num} {byRow : Bool} {Z X C : M.Str}
    (hm:strict M M.zero m) (HI:Injection M m Z) (H:MaskWord M m byRow Z X)
    (HC:CountRows M (maskLength M m byRow) X C) :
    ∀ i,M.le i (maskCap M m byRow)→∀ u v,
      CountAt M (maskLength M m byRow) (M.mul i (maskWidth M m)) u C→
      CountAt M (maskLength M m byRow) (M.mul (suc M i) (maskWidth M m)) v C→
      MaskProfile M i u v byRow := by
  let W:=maskWidth M m
  let L:=maskLength M m byRow
  intro i hi u v hu hv
  have hP:=bounded_induction F B (maskProfileFormula byRow) (pairEnv L W) (fun _=>C) i
    (by
      apply (mask_profile_sem M M.zero L W C byRow).mpr
      intro u v hu hv huB hvB
      have he:=mask_count_first F B S hm H HC ⟨(F.B11 _ _).mp hu,huB⟩ ⟨(F.B11 _ _).mp hv,hvB⟩
      cases byRow
      · change M.le v (M.add u M.zero)
        rw [F.B3,he];exact le_refl F _
      · change v=M.add u M.zero
        rw [F.B3,he])
    (by
      intro j hj hIH
      apply (mask_profile_sem M (suc M j) L W C byRow).mpr
      intro v w hv hw hvB hwB
      have hjC:=strict_le_trans F B S _ _ _ hj hi
      obtain ⟨u,hu⟩:=count_exists F B S HC (mask_start_bound F B S m j byRow hjC.1)
      have hOld:= (mask_profile_sem M j L W C byRow).mp hIH u v
        ((F.B11 _ _).mpr hu.1) hv hu.2 hvB
      cases byRow
      · have hN := col_mask_step F B S hm HI H HC hjC hu ⟨(F.B11 _ _).mp hv,hvB⟩ ⟨(F.B11 _ _).mp hw,hwB⟩
        change M.le w (M.add v (suc M j))
        apply le_cancel_add_right F B S _ _ u
        have hEq : M.add (M.add v (suc M j)) u=suc M (M.add v (M.add u j)) := by
          rw [shift_add F B S v (suc M j) u,F.B4,add_assoc F B S]
        rw [hEq]
        exact le_trans F B S _ _ _ hN (suc_le_suc F _ _ (add_le_add_left F B S _ _ _ hOld))
      · have hN:=row_mask_step F B S hm HI H HC hjC hu ⟨(F.B11 _ _).mp hv,hvB⟩ ⟨(F.B11 _ _).mp hw,hwB⟩
        change w=M.add v (suc M j)
        apply add_cancel_right F B S _ _ u
        change v=M.add u j at hOld
        rw [shift_add F B S v (suc M j) u,F.B4,add_assoc F B S,←hOld]
        exact hN)
  exact (mask_profile_sem M i L W C byRow).mp hP u v ((F.B11 _ _).mpr hu.1)
    ((F.B11 _ _).mpr hv.1) hu.2 hv.2

theorem mask_final_same {m : M.Num} {Z X Y C D : M.Str} (hm:strict M M.zero m)
    (HX:MaskWord M m true Z X) (HY:MaskWord M m false Z Y)
    (HC:CountRows M (maskLength M m true) X C) (HD:CountRows M (maskLength M m false) Y D)
    {u v x y : M.Num}
    (hu:CountAt M (maskLength M m true) (M.mul (suc M m) (maskWidth M m)) u C)
    (hv:CountAt M (maskLength M m true) (M.mul (suc M (suc M m)) (maskWidth M m)) v C)
    (hx:CountAt M (maskLength M m false) (M.mul m (maskWidth M m)) x D)
    (hy:CountAt M (maskLength M m false) (M.mul (suc M m) (maskWidth M m)) y D) :
    M.add y u=M.add v x := by
  let W:=maskWidth M m
  let a:=M.mul (suc M m) W
  let b:=M.mul m W
  have hEq1:M.add a W=M.mul (suc M (suc M m)) W := (suc_mul F B S _ _).symm
  have hEq2:M.add b W=M.mul (suc M m) W := (suc_mul F B S _ _).symm
  have ha:M.le (M.add a W) (maskLength M m true) := by rw [hEq1];exact le_refl F _
  have hb:M.le (M.add b W) (maskLength M m false) := by rw [hEq2];exact le_refl F _
  have hDelta:∀ j,strict M j W→
    (j=W→¬M.bit (M.add a j) X∧M.bit (M.add b j) Y)∧
    (j≠W→(M.bit (M.add a j) X↔M.bit (M.add b j) Y)) := by
    intro j hj
    refine ⟨fun h=>False.elim (hj.2 h),fun _=>?_⟩
    obtain ⟨i,r,hi,hr,he⟩:=mask_coord_cover F B S m j hm hj
    rw [he]
    exact (mask_full F B S HX i r hi hr).trans (mask_full F B S HY i r hi hr).symm
  have h:=count_segment_compare F B S HC HD ha hb hu hx hDelta W (le_refl F _) v y
    (by rw [hEq1];exact hv) (by rw [hEq2];exact hy)
  rcases h with ⟨_,he⟩|⟨hNo,_⟩
  · exact he
  · exact False.elim (hNo.2 rfl)

theorem count_rows_imply_php (R : ∀ h X,M.le (M.length X) h→∃ C,CountRows M h X C) : PHP M := by
  apply Classical.byContradiction
  intro hNo
  obtain ⟨m,Z,HI⟩:=not_php_injection F B S hNo
  obtain ⟨r,hr,_,_⟩:=HI.1 M.zero (F.B9 _)
  have hm:strict M M.zero m := positive_of_strict F B S _ _ hr
  obtain ⟨X,HX⟩:=mask_word_exists F B S m true Z
  obtain ⟨Y,HY⟩:=mask_word_exists F B S m false Z
  obtain ⟨C,HC⟩:=R _ X HX.1
  obtain ⟨D,HD⟩:=R _ Y HY.1
  obtain ⟨u,hu⟩:=count_exists F B S HC (mask_start_bound F B S m (suc M m) true (le_refl F _))
  obtain ⟨v,hv⟩:=count_exists F B S HC (mask_end_bound F B S m (suc M m) true (le_refl F _))
  obtain ⟨x,hx⟩:=count_exists F B S HD (mask_start_bound F B S m m false (le_refl F _))
  obtain ⟨y,hy⟩:=count_exists F B S HD (mask_end_bound F B S m m false (le_refl F _))
  have hR: v=M.add u (suc M m) := mask_profiles F B S hm HI HX HC _ (le_refl F _) u v hu hv
  have hC: M.le y (M.add x m) := mask_profiles F B S hm HI HY HD _ (le_refl F _) x y hx hy
  have hEq:=mask_final_same F B S hm HX HY HC HD hu hv hx hy
  have hLe := add_le_add_right F B S y (M.add x m) u hC
  rw [hEq,hR,shift_add F B S u (suc M m) x,shift_add F B S x m u,add_comm F B S x u] at hLe
  exact not_suc_le_self F m (le_cancel_add_left F B S _ _ _ hLe)

theorem run_implies_php (R : RUN M) : PHP M :=
  count_rows_imply_php F B S (fun h X hX=>run_implies_count_rows F B S R h X hX)

#print axioms mask_profile_sem
#print axioms mask_profiles
#print axioms mask_final_same
#print axioms count_rows_imply_php
#print axioms run_implies_php
end
end PaperI.RelDFA
