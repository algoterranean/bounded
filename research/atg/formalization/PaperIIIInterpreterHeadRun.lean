import PaperIIIInterpreterHeadStep
import PaperIIIInterpreterHeadSyntax

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterMemory ATGPaperIIIInterpreterCheckpoint
open ATGPaperIIIInterpreterChronology ATGPaperIIIInterpreterInitMemory
open ATGPaperIIIInterpreterGrant
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2500000

theorem headPlan_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (g d j p q : M.Num)
    (H : HeadPlan M g d j p q) : M.le p g ∧ M.le q g := by
  let F:=basic_facts M HV s
  rcases H with ⟨S,hS,he,h⟩|⟨_,rfl,rfl⟩
  · exact slotHeads_bound F HV s _ _ _ hS _ _ h
  · exact ⟨F.B9 _,F.B9 _⟩

theorem actual_initial_heads (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W) :
    CmdHead M false (streamRaw M x) (streamTime M g d) W M.zero M.zero ∧
    CmdHead M true (streamRaw M x) (streamTime M g d) W M.zero M.zero := by
  let ss : SEnv M:=fun _=>W
  let BF:=basic_facts M HV ss
  let n:=streamRaw M x
  let T:=streamTime M g d
  have hT : strict M M.zero T := by
    change strict M M.zero (streamTime M g d)
    rw [streamTime_exact M HV ss]
    exact ⟨BF.B9 _,(BF.B1 _).symm⟩
  have V : BView M n T C W F:=B_view M HV n T C W F H.code H.trace
  obtain ⟨HC,HM⟩:=first_checkpoint_memory M HV n T C W F H.code H.trace hT
  rw [command_time_zero M HV ss] at HC HM
  have hzero:M.le (cmdTime M M.zero) T:=by
    change M.le (cmdTime M M.zero) (streamTime M g d)
    rw [streamTime_exact M HV ss]
    exact suc_le_suc BF _ _ (mul_mono_left BF HV ss _ _ _ (BF.B9 _))
  have Shape:=V.shape _ hzero
  exact ⟨(cmdHead_at_state M HV n T _ _ W Shape false 0 0 0 (by decide) (by decide) (by decide) HC.1).mpr
    (HM 0 (by decide)).1,
    (cmdHead_at_state M HV n T _ _ W Shape true 0 0 0 (by decide) (by decide) (by decide) HC.1).mpr
    (HM 1 (by decide)).1⟩

/-- Actual V0 induction over every command checkpoint, including
    nonstandard command indices. No head-position sequence is assumed. -/
theorem actual_head_plan (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (j : M.Num) (hj : M.le j (streamSize M g d)) :
    ∃ p,M.le p g ∧ ∃ q,M.le q g ∧ HeadPlan M g d j p q ∧
      CmdHead M false (streamRaw M x) (streamTime M g d) W j p ∧
      CmdHead M true (streamRaw M x) (streamTime M g d) W j q := by
  let ss : SEnv M:=fun _=>W
  let BF:=basic_facts M HV ss
  let n:=streamRaw M x
  let T:=streamTime M g d
  apply (headInv_sem M BF g d n T j W).mp
  apply bounded_induction BF HV headInvFormula (headInvNums g d n T) ss j
  · apply (headInv_sem M BF g d n T M.zero W).mpr
    exact ⟨M.zero,BF.B9 _,M.zero,BF.B9 _,initial_headPlan BF HV ss g d,
      (actual_initial_heads M HV g d x I G E X F C W H).1,
      (actual_initial_heads M HV g d x I G E X F C W H).2⟩
  · intro k hk IH
    obtain ⟨p,hp,q,hq,plan,hP,hQ⟩:=(headInv_sem M BF g d n T k W).mp IH
    have hkJ:=strict_le_trans BF HV ss _ _ _ hk hj
    rcases plan with ⟨S,hS,he,hheads⟩|⟨he,_,_⟩
    · have hAct:=actual_slot_exec M HV g d x I G E X F C W H hx S hS
      rw [he] at hAct
      have hgT:=streamWidth_time M HV ss g d
      obtain ⟨p',q',hpT',hqT',hP',hQ',hMove⟩ := actual_command_headstep M HV n T k p q W (opcode M I G E S) hAct
        (le_trans BF HV ss _ _ _ hp hgT) (le_trans BF HV ss _ _ _ hq hgT) hP hQ
      have hpPlan:=slot_head_plan_step BF HV ss g d S hS p q p' q' hheads
        ((headStep_slot M I G E S p q p' q').mp hMove)
      rw [he] at hpPlan
      have hb:=headPlan_bound M HV ss _ _ _ _ _ hpPlan
      exact (headInv_sem M BF g d n T (suc M k) W).mpr ⟨p',hb.1,q',hb.2,hpPlan,hP',hQ'⟩
    · exact False.elim (hkJ.2 he)

theorem actual_schedule_heads (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (S : Slot M) (hS : SlotWell M g d S) :
    ∃ p q,SlotHeads M g S p q ∧
      CmdHead M false (streamRaw M x) (streamTime M g d) W (slotAddr M g S) p ∧
      CmdHead M true (streamRaw M x) (streamTime M g d) W (slotAddr M g S) q := by
  let ss : SEnv M:=fun _=>W
  let F0:=basic_facts M HV ss
  have hj:=slot_bound F0 HV ss g d S hS
  obtain ⟨p,hp,q,hq,plan,hP,hQ⟩:=actual_head_plan M HV g d x I G E X F C W H hx _ hj.1
  rcases plan with ⟨R,hR,he,hheads⟩|⟨he,_,_⟩
  · have hr:=slot_injective F0 HV ss g d R S hR hS he
    subst R
    exact ⟨p,q,hheads,hP,hQ⟩
  · exact False.elim (hj.2 he)

theorem actual_head_load (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (u : M.Num) (hu : strict M u g) :
    CmdHead M false (streamRaw M x) (streamTime M g d) W (slotAddr M g (.load u)) u := by
  obtain ⟨p,q,h,hP,_⟩:=actual_schedule_heads M HV g d x I G E X F C W H hx (.load u) hu
  exact h.1 ▸ hP

theorem actual_head_read (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (z a u : M.Num)
    (hz : strict M z d) (ha : strict M a g) (hu : strict M u g) :
    CmdHead M false (streamRaw M x) (streamTime M g d) W (slotAddr M g (.readGate z a u)) u := by
  obtain ⟨p,q,h,hP,_⟩:=actual_schedule_heads M HV g d x I G E X F C W H hx (.readGate z a u) ⟨hz,ha,hu⟩
  exact h.1 ▸ hP

theorem actual_head_put (M : Model) (HV : Satisfies M V0.Axiom) (g d x : M.Num)
    (I G E X F C W : M.Str) (H : InterpreterStreamTrace M g d x I G E X F C W)
    (hx : M.le (streamBlocks M g d) x) (z a : M.Num) (hz : strict M z d) (ha : strict M a g) :
    CmdHead M true (streamRaw M x) (streamTime M g d) W (slotAddr M g (.putGate z a)) a := by
  obtain ⟨p,q,h,_,hQ⟩:=actual_schedule_heads M HV g d x I G E X F C W H hx (.putGate z a) ⟨hz,ha⟩
  exact h.2 ▸ hQ

#print axioms headPlan_bound
#print axioms actual_initial_heads
#print axioms actual_head_plan
#print axioms actual_schedule_heads
#print axioms actual_head_load
#print axioms actual_head_read
#print axioms actual_head_put
end ATGPaperIIIInterpreterSchedule
