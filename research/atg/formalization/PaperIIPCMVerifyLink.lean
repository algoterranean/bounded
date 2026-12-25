import PaperIIPCMVerifyLoadFinish
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyLink
open PaperI.Native PaperI.NativeSATTape PaperI.NativeSATCode
open PCMVerifyLoadCode (wire wire_len)
open PCMVerifyLoadFinish (H head_room)
open PCMDecisionTwin
open PCMClockSplice (Good zeroTape zero_good read_good)
open PCMVerifyMonitor (markerTape marker_good)
open PCMCutoff (iter iter_add)
abbrev L:=PCMVerifyLoadCode.spec
abbrev M:=PCMVerifyTokens.M
def offset : Nat:=L.q+2
def q : Nat:=offset+M.q

def action (s a w v : Nat) : Action :=
  if s<L.q then L.action s a w v
  else if s=L.q then ⟨offset+2*base 0,1,w,1,v,1⟩
  else if s=L.q+1 then ⟨q+1,1,w,1,v,1⟩
  else PCMReuseTwin.embed false offset (M.action (s-offset) a w v)

def spec : Spec where
  q:=q
  action:=action
  pos:=by unfold q offset;omega
  legal:=by
    intro s a w v hs ha hw hv
    unfold action
    split
    · rename_i h
      obtain ⟨hd,hi,h1,h2,h3,h4⟩:=L.legal s a w v h ha hw hv
      simp [hi,h1,h2,h3,h4,q,offset];omega
    · split
      · simp [hw,hv,q,base,offset,PCMVerifyTokens.M,PCMVerifyMonitor.spec,PCMVerifyMonitor.q,PCMVerifyTokens.P,PaperI.NativeSATCode.spec,Q]
      · split
        · simp [hw,hv]
        · rename_i h0 h1
          have hq:s-offset<M.q:=by
            change s<q at hs
            unfold q offset at hs
            unfold offset
            omega
          obtain ⟨hd,hi,h1,h2,h3,h4⟩:=M.legal _ a w v hq ha hw hv
          simp [PCMReuseTwin.embed,hi,h1,h2,h3,h4,q];omega

theorem firstAt:PCMReuseTwin.RuleAt spec L false 0:=by
  refine ⟨by change 0+L.q≤q;unfold q offset;omega,?_⟩
  intro s a w v hs ha hw hv
  simp [spec,action,hs,PCMReuseTwin.embed]

theorem secondAt:PCMReuseTwin.RuleAt spec M false offset:=by
  refine ⟨by rfl,?_⟩
  intro s a w v hs ha hw hv
  have h0:¬offset+s<L.q:=by unfold offset;omega
  have h1:offset+s≠L.q:=by unfold offset;omega
  have h2:offset+s≠L.q+1:=by unfold offset;omega
  simp [spec,action,h0,h1,h2]

theorem assignment_good (T : Nat) (a : Bits) : Good (tapeWord T a) := by
  intro w hw
  simp only [tapeWord,List.mem_cons,List.mem_append] at hw
  rcases hw with h|(h|h)
  · subst w;decide
  · obtain ⟨b,_,rfl⟩:=List.mem_map.mp h
    cases b <;> decide
  · have he:w=0:=(List.mem_replicate.mp h).2
    subst w;decide

theorem enter (a F : Bits) (T : Nat) :
    step .decision (some (code spec)) (wire a F)
      (cfg T L.q (H a) 0 0 (tapeWord T a) (markerTape T a.length))=
      cfg T (offset+2*base 0) (H a) 0 0 (tapeWord T a) (markerTape T a.length) := by
  have hq:L.q<spec.q:=by change L.q<q;unfold q offset;omega
  rw [step_live _ _ _ _ _ _ _ _ _ hq (tape_good _ _ _) (read_good _ _ (marker_good _ _))]
  simp [spec,action,moveInput,moveHead,PCMRight.set_same,Nat.min_eq_right (head_room a F)]

/-- Actual SINGLE native code links the complete loader to the genuine
initialized verifier; no virtual formula end or tape copying assumption.
Every true terminal source run is replayed at its actual earliest
terminal. The total bound is physical loader length + one + scan steps. -/
theorem linked_run (a F : Bits) (T n : Nat) (hT:a.length<T)
    (hs:M.q≤(PCMVerifyTokens.run (wire a F)
      (cfg T (2*base 0) (H a) 0 0 (tapeWord T a) (markerTape T a.length)) n).state) :
    ∃ t,t≤4*a.length+7+n ∧
      iter (step .decision (some (code spec)) (wire a F)) (initial .decision (some (code spec)) T) t=
        PCMReuseTwin.lift false offset T
          (PCMVerifyTokens.run (wire a F) (cfg T (2*base 0) (H a) 0 0 (tapeWord T a) (markerTape T a.length)) n) := by
  have hl:=PCMVerifyLoadFinish.loaded a F T hT
  rw [initial_cfg] at hl
  change PCMTwinEmbed.run L (wire a F) (cfg T 0 0 0 0 (zeroTape T) (zeroTape T)) (4*a.length+6)=_
    at hl
  have hlterm:L.q≤(PCMTwinEmbed.run L (wire a F) (cfg T 0 0 0 0 (zeroTape T) (zeroTape T)) (4*a.length+6)).state:=by
    rw [hl];rfl
  obtain ⟨u,hu,hRun⟩:=PCMReuseTwin.until_terminal spec L false 0 firstAt (wire a F) T 0 0 0 0
    (zeroTape T) (zeroTape T) (zero_good _) (zero_good _) _ hlterm
  rw [hl,PCMReuseTwin.lift_cfg] at hRun
  have hR:iter (step .decision (some (code spec)) (wire a F)) (initial .decision (some (code spec)) T) u=
      cfg T L.q (H a) 0 0 (tapeWord T a) (markerTape T a.length):=by
    rw [initial_cfg];exact hRun
  obtain ⟨v,hv,hTail⟩:=PCMReuseTwin.until_terminal spec M false offset secondAt (wire a F) T (2*base 0) (H a) 0 0
    (tapeWord T a) (markerTape T a.length) (assignment_good _ _) (marker_good _ _) n hs
  refine ⟨u+(1+v),by omega,?_⟩
  rw [iter_add,hR,iter_add]
  have hEnter:iter (step .decision (some (code spec)) (wire a F))
    (cfg T L.q (H a) 0 0 (tapeWord T a) (markerTape T a.length)) 1=
      cfg T (offset+2*base 0) (H a) 0 0 (tapeWord T a) (markerTape T a.length):=by simpa [iter] using enter a F T
  rw [hEnter]
  exact hTail

#print axioms firstAt
#print axioms secondAt
#print axioms linked_run
end ATG.PaperII.PCMVerifyLink
