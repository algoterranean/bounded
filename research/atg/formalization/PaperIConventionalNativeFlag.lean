import PaperIConventionalNativePlan
import PaperIConventionalTrackCoordinates

/-! The two actual physical sweep flag outputs, after normalization by the
actual sentinels and origin, equal every native head marker after the
actual row. The supplied grid width bounds all old heads. -/
namespace PaperI.ConventionalTrack
open PaperI.Native
noncomputable section
set_option maxHeartbeats 900000

theorem native_grid_length (F:Bits) (c:PaperI.Native.Config) (H:Nat) : (nativeGrid F c H).length=H+1 := by
  simp [nativeGrid]

theorem native_grid_at (F:Bits) (c:PaperI.Native.Config) (H k:Nat) (hk:k<H+1) :
    (nativeGrid F c H)[k]'(by rwa [native_grid_length])=nativeColumn F c k := by
  simp [nativeGrid,hk]

theorem native_full_flags (F:Bits) (C:Code) (T i H:Nat) (c:PaperI.Native.Config)
    (h:Inv .decision (some C) F T i c) (hi:i≤H) (hf:F.length+1≤H)
    (r:Row) (hr:∀ a∈r.actions,a<3) (k:Nat) (hk:k<H+1) (j:Fin 6) :
    let A:=actualPlan r (expectedMem F c)
    let L:=actualLeft r (originMask c)
    (((fullGrid A L (nativeGrid F c H))[k]'(by rw [full_length,native_grid_length];exact hk)) j).flag=
      (nativeColumn F (applyRow .decision F c r) k j).flag := by
  dsimp only
  have hb:=head_bound F C T i H c h hi hf j
  have hm:=actual_head_after F C T i c h r hr j
  rw [flag_full (actualPlan r (expectedMem F c)) (actualLeft r (originMask c))
    (nativeGrid F c H) k (by rwa [native_grid_length]) j (direction_disjoint r _ _ j)]
  simp only [nativeColumn,hm,native_grid_length,actualPlan]
  by_cases hl:actualLeft r (originMask c) j=true
  · simp only [hl,if_true]
    have hp:0<nativeHead c j:=by
      simp [actualLeft,originMask] at hl
      omega
    by_cases hk1:k+1<H+1
    · rw [dif_pos hk1,native_grid_at F c H (k+1) hk1]
      simp [nativeColumn,show (k+1=nativeHead c j)↔k=nativeHead c j-1 by omega]
    · rw [dif_neg hk1]
      have hn:k≠nativeHead c j-1:=by omega
      simp [hn]
  · have hl':actualLeft r (originMask c) j=false:=Bool.eq_false_of_not_eq_true hl
    simp only [hl',Bool.false_eq_true,if_false]
    by_cases hr':actualRight r (expectedMem F c) j=true
    · simp only [hr',if_true]
      by_cases hz:k=0
      · simp [hz]
      · rw [dif_neg hz,native_grid_at F c H (k-1) (by omega)]
        simp [nativeColumn,show (k-1=nativeHead c j)↔k=nativeHead c j+1 by omega]
    · have hr'':actualRight r (expectedMem F c) j=false:=Bool.eq_false_of_not_eq_true hr'
      simp only [hr'',Bool.false_eq_true,if_false]
      rw [native_grid_at F c H k hk]
      rfl

#print axioms native_grid_length
#print axioms native_grid_at
#print axioms native_full_flags
end
end PaperI.ConventionalTrack
