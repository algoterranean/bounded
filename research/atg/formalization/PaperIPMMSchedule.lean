import PaperIPMMCalibrated

namespace PaperI.PMM
open ATG.GuardedGateCompiler PaperI.HardNative
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

/-- Fixed depth d, parent exponent c, fan exponent b: choose one positive
denominator a and constant final height r. On every sufficiently large
scale t=a*v, the actual integer schedule exists, halving exponent by a
fixed factor at each depth. -/
theorem eventual_depth_schedule (H : Nat→Nat) (hH:SmallAtScale H) (d c b : Nat) :
    ∃ a r,0<a ∧ 0<r ∧ ∃ V,∀ v≥V,∀ k≤a*v,∀ m≤2^(c*(a*v)),∀ B≤2^(b*(a*v)),
      DepthSchedule B (H (a*v)) k (2^(a*v)) d m (2^v) r := by
  induction d generalizing c with
  | zero=>
    exact ⟨1,1,by decide,by decide,0,fun v _ k hk m hm B hB=>by simpa using DepthSchedule.zero (B:=B) (H:=H v) (k:=k) (N:=2^v) m⟩
  | succ d ih=>
    obtain ⟨a,r,ha,hr,V,hV⟩:=ih (c+b)
    obtain ⟨W,hW⟩:=calibrated_margin H hH a c r ha hr
    let s:=stageS a c
    let A:=a*(4*(r+1))
    refine ⟨A,r*(4*r*s),by unfold A;positivity,by unfold s stageS;positivity,max V W,?_⟩
    intro v hv k hk m hm B hB
    let u:=4*(r+1)*v
    have ht:A*v=a*u:=by unfold A u;ring
    have hVu:V≤u:=by
      have hh:V≤v:=(le_max_left V W).trans hv
      exact hh.trans (by dsimp [u];nlinarith)
    have hWv:W≤v:=(le_max_right V W).trans hv
    rw [ht] at hk hm hB ⊢
    have hmb:m*B≤2^((c+b)*(a*u)):=by
      apply (Nat.mul_le_mul hm hB).trans
      rw [←pow_add,Nat.add_mul]
    have hsc:=hV u hVu k hk (m*B) hmb B hB
    obtain ⟨hl,hs,hn,hroom,hscale⟩:=hW v hWv k hk m hm
    exact DepthSchedule.step hsc hl hs hn hroom hscale

#print axioms eventual_depth_schedule
end
end PaperI.PMM
