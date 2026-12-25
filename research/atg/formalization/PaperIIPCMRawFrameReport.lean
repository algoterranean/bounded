import PaperIIPCMRawFrameHorizon
set_option maxHeartbeats 700000
namespace ATG.PaperII.PCMRawFrameReport
open PaperI.Native Loader Comparator FiniteList SourceModel
open PCMRawFrameRegenerate PCMRawFrameHorizon PCMRawFrameAdapterRich
open DynamicStages SourceStageAdequacy
open SourceVirtualInput (Search)
open PCMRawFrameCleanupPath (blank blank_initial)

def ticks (P:Search)(d r:Nat)(G H:Routine)(x:Word):Nat:=
  let C:=negativeCode P r H x
  let n:=cap d r G H x
  (firstTerminal (step .decision (some C) (value G x)) C.q
    (initial .decision (some C) n) n).getD 0

def report (P:Search)(d r:Nat)(G H:Routine)(x:Word)(T:Nat):CheckReport:=
  let C:=negativeCode P r H x
  let t:=ticks P d r G H x
  ⟨t,rowAt C (value G x) (max T t) t,[],[]⟩

theorem ref (P:Search)(d:Nat)(HP:SourceContract P d)(r:Nat)(G H:Routine)(x:Word):
    let C:=negativeCode P r H x
    let F:=value G x
    let a:=value H x
    let T:=cap d r G H x
    let t:=ticks P d r G H x
    let z:=rowAt C F T t
    0<t ∧ t≤T ∧ Runs C F (initial .decision (some C) T) t z ∧
      z.state=(if PCMFixedLane.RLane r x.length (mark F) (mark a) then C.q else C.q+1) ∧
      (PCMFixedLane.RLane r x.length (mark F) (mark a)=false→z=shiftConfig (C.q+1) (KeyMove.initialCfg [] [] T)):=by
  intro C F a T t z
  obtain ⟨hc,u,hu,hub,v,hv,hs,hcFail⟩:=matching_run P d HP r G H x T (Nat.le_refl _)
  change u≤T at hub
  change v.state=(if PCMFixedLane.RLane r x.length (mark F) (mark a) then C.q else C.q+1) at hs
  have hstop:C.q≤v.state:=by rw [hs];split<;>omega
  have hTicks:=terminal_index C F T T u v hub hstop hv
  have he:t=u:=by dsimp [t,ticks,C,F,T] at hTicks ⊢;rw [hTicks];rfl
  have hz:z=v:=by dsimp [z];rw [he];exact runs_row _ _ _ _ _ hv
  rw [he,hz]
  exact ⟨hu,hub,hv,hs,hcFail⟩

theorem report_verdict (P:Search)(d:Nat)(HP:SourceContract P d)(r:Nat)(G H:Routine)(x:Word)(T:Nat):
    (report P d r G H x T).last.state=
      (if PCMFixedLane.RLane r x.length (mark (value G x)) (mark (value H x))
        then (negativeCode P r H x).q else (negativeCode P r H x).q+1):=by
  obtain ⟨_,ht,_,hs,_⟩:=ref P d HP r G H x
  change (rowAt (negativeCode P r H x) (value G x) (max T (ticks P d r G H x)) (ticks P d r G H x)).state=_
  rw [horizon_state _ _ _ (cap d r G H x) _ (legal P d HP r G H x) (Nat.le_max_right _ _) ht]
  exact hs

theorem verdict (P:Search)(d:Nat)(HP:SourceContract P d)(r:Nat)(G H:Routine)(x:Word)(T:Nat):
    checkOK (negativeCode P r H x) (report P d r G H x T) ↔
      PCMFixedLane.RLane r x.length (mark (value G x)) (mark (value H x))=true:=by
  unfold checkOK
  rw [report_verdict P d HP r G H x T]
  split<;>simp_all

theorem stable (P:Search)(d:Nat)(HP:SourceContract P d)(r:Nat)(G H:Routine)(x:Word)(T S:Nat):
    reportShape (negativeCode P r H x) (report P d r G H x T) (report P d r G H x S):=by
  exact ⟨rfl,rfl,rfl,(verdict P d HP r G H x T).trans (verdict P d HP r G H x S).symm⟩

theorem ready (P:Search)(d:Nat)(HP:SourceContract P d)(r:Nat)(G H:Routine)(x:Word)(T:Nat)
    (ht:ticks P d r G H x≤T):
    checkReady (negativeCode P r H x) (value G x) T (report P d r G H x T):=by
  let C:=negativeCode P r H x
  let F:=value G x
  let S:=cap d r G H x
  let t:=ticks P d r G H x
  obtain ⟨hp,hS,hr,hs,hclean⟩:=ref P d HP r G H x
  have hlegal:=legal P d HP r G H x
  have hT:t≤T:=ht
  have hrow:(report P d r G H x T).last=rowAt C F T t:=by
    change rowAt C F (max T t) t=_
    rw [Nat.max_eq_left hT]
  refine ⟨hp,?_,?_⟩
  · rw [hrow]
    exact horizon_runs C F T S t hlegal hT hS hr
  · by_cases h:PCMFixedLane.RLane r x.length (mark F) (mark (value H x))=true
    · left
      rw [report_verdict P d HP r G H x T,if_pos h]
    · right
      have hf:PCMFixedLane.RLane r x.length (mark F) (mark (value H x))=false:=Bool.eq_false_iff.mpr h
      refine ⟨?_,?_,?_⟩
      · rw [report_verdict P d HP r G H x T,if_neg h]
      · simp [report,KeyMove.K]
      · rw [hrow]
        have hb:rowAt C F S t=blank S (C.q+1):=by
          rw [hclean hf,←blank_initial S]
          rfl
        rw [horizon_blank C F T S t (C.q+1) hlegal hT hS hb]
        change blank T (C.q+1)=shiftConfig (C.q+1) (KeyMove.initialCfg [] [] T)
        rw [←blank_initial T]
        rfl

theorem time_le (P:Search)(d:Nat)(HP:SourceContract P d)(r:Nat)(G H:Routine)(x:Word):
    ticks P d r G H x≤cap d r G H x:=(ref P d HP r G H x).2.1

#print axioms ref
#print axioms verdict
#print axioms stable
#print axioms ready
end ATG.PaperII.PCMRawFrameReport
