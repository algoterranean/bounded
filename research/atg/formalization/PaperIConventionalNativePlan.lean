import PaperIConventionalNativeRead
import PaperIConventionalForward

/-! Normalize the actual native action at the actual read-only input
sentinel and all six left boundaries. The finite mode data consists only
of the native row, the previous scanned tuple, and the first column's
six origin flags. No unbounded head address enters the controller. -/
namespace PaperI.ConventionalTrack
open PaperI.Native
noncomputable section
set_option maxHeartbeats 900000

def originMask (c:PaperI.Native.Config) : Carry := fun j=>decide (nativeHead c j=0)
def actionDir (r:Row) (j:Fin 6) : Nat := r.actions.getD (5+j.val) 1
def actualLeft (r:Row) (orig:Carry) : Carry := fun j=>decide (actionDir r j=0) && !orig j
def actualRight (r:Row) (m:Mem) : Carry :=
  fun j=>decide (actionDir r j=2) && !(decide (j=0) && decide (m j=3))
def actualPlan (r:Row) (m:Mem) : ForwardPlan where
  right:=actualRight r m
  write:=fun j=>decide (j≠0)
  value:=fun j=>⟨r.actions.getD (j.val-1) 0 %4,Nat.mod_lt _ (by decide)⟩

theorem origin_exact (F:Bits) (c:PaperI.Native.Config) (j:Fin 6) :
    (nativeColumn F c 0 j).flag=originMask c j := by
  simp [nativeColumn,originMask,eq_comm]

theorem direction_disjoint (r:Row) (orig:Carry) (m:Mem) (j:Fin 6)
    (h:actualLeft r orig j=true) : (actualPlan r m).right j=false := by
  simp [actualLeft] at h
  simp [actualPlan,actualRight,h.1]

theorem input_mem_is_right (F:Bits) (C:Code) (T i:Nat) (c:PaperI.Native.Config)
    (h:Inv .decision (some C) F T i c) :
    expectedMem F c 0=3 ↔ c.inputHead=F.length+1 := by
  rw [←Fin.val_inj]
  change (expectedMem F c 0).val=3 ↔ _
  rw [expected_input]
  have hb:=h.2.1
  unfold inputSymbol
  by_cases h0:c.inputHead=0
  · simp [h0]
  · by_cases hh:c.inputHead≤F.length
    · cases hb':F.getD (c.inputHead-1) false <;> simp [h0,hh,bitNat,hb'] <;> omega
    · simp [h0,hh]<;> omega

theorem actual_head_after (F:Bits) (C:Code) (T i:Nat) (c:PaperI.Native.Config)
    (h:Inv .decision (some C) F T i c) (r:Row) (hr:∀ a∈r.actions,a<3) (j:Fin 6) :
    nativeHead (applyRow .decision F c r) j =
      if actualLeft r (originMask c) j then nativeHead c j-1
      else if actualRight r (expectedMem F c) j then nativeHead c j+1
      else nativeHead c j := by
  have ha:actionDir r j<3:=valid_getD hr _ _ (by decide)
  by_cases hj:j=0
  · subst j
    have hb:=h.2.1
    have hs:=input_mem_is_right F C T i c h
    change r.actions.getD 5 1<3 at ha
    change min (F.length+1) (moveHead c.inputHead (r.actions.getD 5 1)) =
      if decide (r.actions.getD 5 1=0) && !decide (c.inputHead=0) then c.inputHead-1
      else if decide (r.actions.getD 5 1=2) && !decide (expectedMem F c 0=3) then c.inputHead+1
      else c.inputHead
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,hs]
    generalize hdir:r.actions.getD 5 1=a at ha ⊢
    unfold moveHead
    by_cases h0:a=0
    · by_cases hz:c.inputHead=0 <;> simp [h0,hz] <;> omega
    · by_cases h1:a=1
      · simp [h1]<;> omega
      · have h2:a=2:=by omega
        by_cases hz:c.inputHead=F.length+1 <;> simp [h2,hz] <;> omega
  · have hj':j.val-1<5:=by have:=j.isLt<;> omega
    have he : 6+(j.val-1)=5+j.val:=by
      have hv:0<j.val:=by
        by_contra hn
        have hz:j.val=0:=by omega
        exact hj (Fin.ext hz)
      omega
    have hh:nativeHead (applyRow .decision F c r) j =
        moveHead (nativeHead c j) (actionDir r j) := by
      simp only [nativeHead,hj,if_false,applyRow,tapes,actionDir]
      simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj',he]
    rw [hh]
    simp only [actualLeft,actualRight,originMask,hj,decide_false,Bool.false_and,Bool.not_false,Bool.and_true]
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    unfold moveHead
    by_cases h0:actionDir r j=0
    · simp [h0]<;> omega
    · by_cases h1:actionDir r j=1
      · simp [h1]<;> omega
      · have h2:actionDir r j=2:=by omega
        simp [h2]<;> omega

#print axioms origin_exact
#print axioms direction_disjoint
#print axioms input_mem_is_right
#print axioms actual_head_after
end
end PaperI.ConventionalTrack
