import PaperIIPCMRawFrameCleanupErase
import PaperIIPCMRawFrameTallyWhole
import PaperIINormalizedCleanup
set_option maxHeartbeats 700000
namespace ATG.PaperII.PCMRawFrameCleanupPath
open PaperI.Native PCMDecisionFull PCMRawFrameChain
open PCMRawFrameTally (tally)
open PCMClockSplice (Good zeroTape zero_good)
open Loader FiniteList
open PCMCutoff (iter)
open SourceVirtualInput (Search inputTape originTape input_good origin_good)
open PCMSearchBuffer (srun exact_buffer)
open PCMRawFrameTallyRun (lift lift_cfg)

def fragments:List Code:=
  [code PCMRawFrameCleanupRewind.spec,code PCMRawFrameCleanupWipe.spec,code PCMRawFrameCleanupErase.spec]

def rejectSpec:Spec where
  q:=1
  action:=fun _ _ a b c d e=>⟨2,1,a,1,b,1,c,1,d,1,e,1⟩
  pos:=by decide
  legal:=by intro s u a b c d e hs hu ha hb hc hd he;simp [ha,hb,hc,hd,he]

def cleaner:Code:=link fragments (code rejectSpec)

def blank (T s:Nat):Config:=cfg s 0 0 0 0 0 0 (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T)

theorem blank_initial (T:Nat):blank T 0=KeyMove.initialCfg [] [] T:=by
  unfold blank KeyMove.initialCfg KeyMove.cfg cfg zeroTape
  rw [←KeyMove.blank_tab]
  congr

theorem reject_step (F:Word)(T:Nat):
    step .decision (some (code rejectSpec)) F (blank T 0)=blank T 2:=by
  unfold blank
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
    (PCMClockSplice.read_good _ _ (zero_good _)) (PCMClockSplice.read_good _ _ (zero_good _))
    (PCMClockSplice.read_good _ _ (zero_good _)) (PCMClockSplice.read_good _ _ (zero_good _))
    (PCMClockSplice.read_good _ _ (zero_good _))]
  simp [rejectSpec,moveHead,moveInput]

theorem reject_run (F:Word)(T:Nat):Runs (code rejectSpec) F (blank T 0) 1 (blank T 2):=by
  refine ⟨?_,?_⟩
  · rw [endAt,tr,←PCMCutoff.iter_chain];exact reject_step F T
  · intro j hj
    have h:j=0:=by omega
    subst j
    change 0<1
    decide

theorem path (F:Word)(T N k l m n:Nat)(A B C D:List Nat)
    (gA:Good A)(gB:Good B)(gC:Good C)(gD:Good D)
    (lA:A.length=T+1)(lB:B.length=T+1)(lC:C.length=T+1)(lD:D.length=T+1)
    (sA:∀ j,N<j→A.getD j 0=0)(sB:∀ j,N<j→B.getD j 0=0)
    (sC:∀ j,N<j→C.getD j 0=0)(sD:∀ j,N<j→D.getD j 0=0)
    (hk:k≤N+1)(hl:l≤N+1)(hm:m≤N+1)(hn:n≤N+1)(hT:N+1≤T):
    Path F fragments (cfg 0 0 k l m n (N+1) A B C D (tally T N)) (blank T 0) (3*N+6):=by
  have h1:=PCMRawFrameCleanupRewind.rewind F T N k l m n (N+1) A B C D gA gB gC gD hk hl hm hn hT
  have h2:=PCMRawFrameCleanupWipe.full F T N A B C D gA gB gC gD lA lB lC lD sA sB sC sD hT
  have h3:=PCMRawFrameCleanupErase.from_wipe F T N hT
  rw [show 3*N+6=N+1+1+(N+2+(N+2+0)) by omega]
  unfold fragments
  refine Path.cons _ _ _ _ _ _ _ (code_legal _) (by change 0<1;decide) h1 rfl ?_
  refine Path.cons _ _ _ _ _ _ _ (code_legal _) (by change 0<1;decide) h2 rfl ?_
  refine Path.cons _ _ _ _ _ _ _ (code_legal _) (by change 0<1;decide) h3 rfl ?_
  exact Path.nil _

theorem lift_path (P:Search)(F G:Word)(T u:Nat)
    (hT:F.length+1+u+1≤T):
    let N:=F.length+1+u
    Path G fragments {lift P T F 0 N (srun P F T u) with state:=0} (blank T 0) (3*N+6):=by
  intro N
  have hn:N=F.length+1+u:=rfl
  obtain ⟨s,h,k,l,A,B,hout,he,_,_,gA,gB⟩:=exact_buffer P F T u (by omega)
  have hi:=SourceVirtualWhole.source_inv P F T u
  have hb:=NormalizedCleanup.search_blank (PCMSearchTwin.code P) F T u (PCMSearchTwin.code_legal P)
  rw [←SourceSerialPhase.iter_eq] at hb
  change GeneratedList.BlankFrom (srun P F T u) u at hb
  rw [he] at hi hb
  have hh:h≤F.length+1:=hi.2.1
  have hk:k≤u:=hi.2.2.2.1 k (by simp [PCMSearchTwin.cfg])
  have hl:l≤u:=hi.2.2.2.1 l (by simp [PCMSearchTwin.cfg])
  have lA:A.length=T+1:=(hi.2.2.2.2.2.1 A (by simp [PCMSearchTwin.cfg])).1
  have lB:B.length=T+1:=(hi.2.2.2.2.2.1 B (by simp [PCMSearchTwin.cfg])).1
  have sA:∀ j,N<j→A.getD j 0=0:=by
    intro j hj;exact hb 0 j (by omega)
  have sB:∀ j,N<j→B.getD j 0=0:=by
    intro j hj;exact hb 1 j (by omega)
  have sC:∀ j,N<j→(inputTape T F).getD j 0=0:=by
    intro j hj
    rw [SourceVirtualInput.data_at]
    simp [show j≠0 by omega,show ¬j≤F.length by omega]
  have sD:∀ j,N<j→(originTape T).getD j 0=0:=by
    intro j hj;rw [SourceVirtualInput.marker_at];simp [show j≠0 by omega]
  rw [he,lift_cfg]
  exact path G T N k l h h A B (inputTape T F) (originTape T) gA gB (input_good _ _) (origin_good _)
    lA lB (SourceVirtualInput.input_length _ _ (by omega)) (SourceVirtualInput.origin_length _)
    sA sB sC sD (by omega) (by omega) (by omega) (by omega) (by omega)

theorem width_frag:width fragments=3:=by decide

theorem cleaner_q:cleaner.q=4:=by rw [cleaner,link_q,width_frag];rfl

theorem cleaner_from_lift (P:Search)(F G:Word)(T u i:Nat)
    (hT:F.length+1+u+1≤T)
    (hi:Inv .decision (some cleaner) G T i {lift P T F 0 (F.length+1+u) (srun P F T u) with state:=0}):
    Legal .decision cleaner ∧
    ∃ t,t≤3*(F.length+1+u)+7 ∧
      Runs cleaner G {lift P T F 0 (F.length+1+u) (srun P F T u) with state:=0} t
        (shiftConfig (cleaner.q+1) (KeyMove.initialCfg [] [] T)):=by
  obtain ⟨hl,t,ht,hr⟩:=linked G (code rejectSpec) (code_legal _) fragments _ _ _ (lift_path P F G T u hT) T i hi (reject_run G T)
  refine ⟨hl,t,by omega,?_⟩
  rw [width_frag] at hr
  rw [cleaner_q,←blank_initial T]
  exact hr

#print axioms lift_path
#print axioms cleaner_from_lift
end ATG.PaperII.PCMRawFrameCleanupPath
