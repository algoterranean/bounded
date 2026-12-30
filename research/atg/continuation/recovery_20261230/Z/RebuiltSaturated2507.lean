import Std
/-! Rebuilt from retained conversation. This is representative standalone
logic, not a byte-identical artifact or kernel proof of saturation/model construction. -/
namespace RebuiltSaturated2507

theorem total_reservoir {I W : Type} (D:I→Prop) (P:I→W→Prop)
    (Cap:Nat→W→Prop) (cofinal:∀ w,∃ j,Cap j w)
    (mono:∀ j k, j≤k→∀ w,Cap j w→Cap k w)
    (realize:(∀ k,∃ i,D i ∧ ∀ j≤k,∀ w,Cap j w→¬P i w)→
      ∃ i,D i ∧ ∀ j w,Cap j w→¬P i w)
    (total:∀ i,D i→∃ w,P i w) :
    ∃ j,∀ i,D i→∃ w,Cap j w ∧ P i w := by
  classical
  apply Classical.byContradiction
  intro hno
  have hf:∀ k,∃ i,D i ∧ ∀ j≤k,∀ w,Cap j w→¬P i w := by
    intro k
    apply Classical.byContradiction
    intro hn
    apply hno
    refine ⟨k,?_⟩
    intro i hi
    apply Classical.byContradiction
    intro hw
    apply hn
    refine ⟨i,hi,?_⟩
    intro j hj w hc hp
    exact hw ⟨w,mono j k hj w hc,hp⟩
  obtain ⟨i,hi,hall⟩:=realize hf
  obtain ⟨w,hw⟩:=total i hi
  obtain ⟨j,hj⟩:=cofinal w
  exact hall j w hj hw

theorem finite_nested {M : Type} (Ext:M→M→Prop) (W:M→Nat→Prop)
    (Absent:M→Nat→Prop) (m:M)
    (single:∀ i,Absent m i→∃ n,Ext m n ∧ W n i)
    (restrict:∀ n i j,i≤j→W n j→W n i)
    (refl:Ext m m) (L:List Nat) (h:∀ i∈L,Absent m i) :
    ∃ n,Ext m n ∧ ∀ i∈L,W n i := by
  cases L with
  | nil=>exact ⟨m,refl,by simp⟩
  | cons a l=>
    have hm:∃ j∈a::l,∀ i∈a::l,i≤j:=by
      induction l generalizing a with
      | nil=>exact ⟨a,by simp,by simp⟩
      | cons b l ih=>
        obtain ⟨k,hk,hmax⟩:=ih b (fun i hi=>h i (List.mem_cons_of_mem _ hi))
        by_cases he:a≤k
        · exact ⟨k,List.mem_cons_of_mem _ hk,fun i hi=>by
            rcases List.mem_cons.mp hi with rfl|hm
            · exact he
            · exact hmax i hm⟩
        · exact ⟨a,by simp,fun i hi=>by
            rcases List.mem_cons.mp hi with rfl|hm
            · exact Nat.le_refl _
            · have hh:=hmax i hm;omega⟩
    obtain ⟨j,hj,hmax⟩:=hm
    obtain ⟨n,hn,hw⟩:=single j (h j hj)
    exact ⟨n,hn,fun i hi=>restrict n i j (hmax i hi) hw⟩

theorem completed_boundary {I:Type} (Old:I→Prop) (Pos Proof:I→Prop)
    (prev:I→I) (allOld:∀ i,Old i)
    (complete:∀ i,Old i→Pos i∨Proof i)
    (boundary:∃ i,Pos (prev i) ∧ ¬Pos i) :
    ∃ i,Pos (prev i) ∧ Proof i := by
  obtain ⟨i,hp,hn⟩:=boundary
  exact ⟨i,hp,(complete i (allOld i)).resolve_left hn⟩

theorem monotone_stabilized {I S:Type} (le:S→S→Prop) (A:S→I→Prop)
    (mono:∀ s t i,le s t→A s i→A t i)
    (t:S) (covers:∀ i,(∃ s,A s i)→∃ s,le s t ∧ A s i) :
    ∀ i,A t i ↔ ∃ s,A s i := by
  intro i
  constructor
  · intro h;exact ⟨t,h⟩
  · intro h;obtain ⟨s,hs,ha⟩:=covers i h;exact mono s t i hs ha

theorem no_relative_gap {I W:Type} (P:I→W→Prop) (prev:I→I)
    (SizeCap:W→W→Prop) (valid:I→Prop)
    (h:¬∃ i p,valid i ∧ P i p ∧ ∀ q,SizeCap p q→¬P (prev i) q) :
    ∀ i p,valid i→P i p→∃ q,SizeCap p q ∧ P (prev i) q := by
  classical
  intro i p hi hp
  apply Classical.byContradiction
  intro hn
  exact h ⟨i,p,hi,hp,fun q hq hP=>hn ⟨q,hq,hP⟩⟩

#print axioms total_reservoir
#print axioms finite_nested
#print axioms completed_boundary
#print axioms monotone_stabilized
#print axioms no_relative_gap
end RebuiltSaturated2507
