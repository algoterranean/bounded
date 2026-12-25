import PaperIIPCMRawFrameCleanAdapter
import PaperIISourceStageAdequacy
set_option maxHeartbeats 650000
namespace ATG.PaperII.PCMRawFrameRegenerate
open PaperI.Native Loader Comparator FiniteList SourceModel
open PCMRawFrameCleanAdapter PCMRawFrameAdapterRich PCMRawFrameComplete
open DynamicStages
open SourceVirtualInput (Search)

def negativeCode (P:Search)(r:Nat)(H:Routine)(x:Word):Code:=
  branchCode (NormalizedSearch.code H.code x) (cleanAdapter P r x.length) 0 0

def cap (d r:Nat)(G H:Routine)(x:Word):Nat:=
  let F:=value G x
  let a:=value H x
  let w:=query r x.length F a
  4*firstTime H x+7+elapsedBound r x.length F a d+w.length+2+(w.length+2)^d

/-- Literal same H-source regeneration from blank, as existing dynamic
stage requires. On its matching G(x) formula, verdict is exact RLane;
false terminal restores all five physical tapes and their heads. -/
theorem matching_run (P:Search)(d:Nat)(HP:SourceContract P d)
    (r:Nat)(G H:Routine)(x:Word)(T:Nat)(hT:cap d r G H x≤T):
    let F:=value G x
    let a:=value H x
    Legal .decision (negativeCode P r H x) ∧
    ∃ t,0<t ∧ t≤cap d r G H x ∧ ∃ z,
      Runs (negativeCode P r H x) F (initial .decision (some (negativeCode P r H x)) T) t z ∧
      z.state=(if PCMFixedLane.RLane r x.length (mark F) (mark a) then (negativeCode P r H x).q else (negativeCode P r H x).q+1) ∧
      (PCMFixedLane.RLane r x.length (mark F) (mark a)=false→
        z=shiftConfig ((negativeCode P r H x).q+1) (KeyMove.initialCfg [] [] T)):=by
  intro F a
  let A:=NormalizedSearch.code H.code x
  let B:=cleanAdapter P r x.length
  let tH:=firstTime H x
  let mid:=shiftConfig A.q (KeyMove.initialCfg a [] T)
  have hcap:cap d r G H x=4*tH+7+elapsedBound r x.length F a d+
      (query r x.length F a).length+2+((query r x.length F a).length+2)^d:=rfl
  rw [hcap] at hT
  have hH:tH<T:=by omega
  have ha:Legal .decision A:=NormalizedSearch.code_legal H.code x H.legal
  have hGen:=NormalizedCleanup.normalized_ready H.code x F T tH (sourceAt H x T tH)
    H.legal (actual_sourceRun H x T (by omega)) (actual_stop H x T (by omega)) hH
  rw [actual_value H x T (by omega)] at hGen
  have hRun:Runs A F (initial .decision (some A) T) (4*tH+7) mid:=hGen.2.2
  have hiA:Inv .decision (some A) F T 0 (initial .decision (some A) T):=initial_inv _ _ _ _
  have hiM:=run_inv A F _ mid T 0 (4*tH+7) ha hiA hRun
  have hiB:Inv .decision (some B) F T (0+(4*tH+7)) {mid with state:=0}:=
    inv_replace_state A B F T _ 0 mid hiM (Nat.zero_le _)
  obtain ⟨hb,v,hv,hvb,z,hR,hz,hclean⟩:=clean_run P d HP r x.length F a T (4*tH+7) (by omega)
  have hR':Runs B F {mid with state:=0} v z:=hR
  have hJoin:=run_branch_then A B F _ mid z T 0 (4*tH+7) v 0 0 0 ha hb hiA (by omega) hRun
    (Or.inl ⟨rfl,rfl⟩) hR' hiB
  have hC:Legal .decision (negativeCode P r H x):=branch_legal_wide A B 0 0 ha hb (Nat.zero_le _) (Nat.zero_le _)
  rw [same_origin A (negativeCode P r H x) T ha hC] at hJoin
  refine ⟨hC,4*tH+7+v,by omega,by rw [hcap];omega,shiftConfig A.q z,hJoin,?_,?_⟩
  · change A.q+z.state=_
    rw [hz]
    split<;>rfl
  · intro hfalse
    rw [hclean hfalse,DynamicStages.shift_twice]
    change shiftConfig (A.q+(B.q+1)) (KeyMove.initialCfg [] [] T)=shiftConfig (A.q+B.q+1) (KeyMove.initialCfg [] [] T)
    rw [Nat.add_assoc]

theorem legal (P:Search)(d:Nat)(HP:SourceContract P d)(r:Nat)(G H:Routine)(x:Word):
    Legal .decision (negativeCode P r H x):=
  (matching_run P d HP r G H x (cap d r G H x) (Nat.le_refl _)).1

#print axioms matching_run
#print axioms legal
end ATG.PaperII.PCMRawFrameRegenerate
