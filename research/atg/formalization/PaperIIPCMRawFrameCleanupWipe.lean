import PaperIIPCMRawFrameCleanupRewind
set_option maxHeartbeats 500000
namespace ATG.PaperII.PCMRawFrameCleanupWipe
open PaperI.Native PCMDecisionFull
open PCMRawFrameTally (tally tallyAt tally_good)
open PCMClockSplice (Good read_good zeroTape zero_good)
open KeyMove (tab tab_get tab_set blank_tab)
open PCMCutoff (iter)

def mask (T i:Nat)(f:Nat→Nat):List Nat:=tab T (fun j=>if j < i then 0 else f j)

theorem mask_good (T i:Nat)(f:Nat→Nat)(hf:∀ j,f j < 3):Good (mask T i f):=by
  intro a ha
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp ha
  split
  · decide
  · exact hf _

theorem mask_step (T i:Nat)(f:Nat→Nat)(hi:i ≤ T):
    (mask T i f).set i 0=mask T (i+1) f:=by
  rw [mask,tab_set _ _ _ _ hi]
  unfold mask
  apply congrArg (tab T)
  funext j
  by_cases h:j=i
  · subst j;simp
  · by_cases hj:j < i
    · simp [h,hj,show j < i+1 by omega]
    · simp [h,hj,show ¬j < i+1 by omega]

theorem mask_zero (T:Nat)(f:Nat→Nat):mask T 0 f=tab T f:=by simp [mask]

theorem mask_done (T N:Nat)(f:Nat→Nat)(h:∀ j,N < j→f j=0):
    mask T (N+1) f=zeroTape T:=by
  rw [mask,zeroTape,←blank_tab]
  apply congrArg (tab T)
  funext j
  by_cases hj:j < N+1
  · simp [hj]
  · simp [hj,h j (by omega)]

theorem tab_rebuild (T:Nat)(A:List Nat)(hA:A.length=T+1):
    tab T (fun j=>A.getD j 0)=A:=by
  apply List.ext_getElem
  · rw [KeyMove.tab_length,hA]
  · intro i hi hj
    simp [tab,List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

/-- Real forward sweep: the tally alone controls the extent, even
when physical workspace arrays have arbitrarily long internal zero holes. -/
def spec:Spec where
  q:=1
  action:=fun _ _ a b c d e=>
    if e=0 then ⟨1,1,a,1,b,1,c,1,d,1,e,1⟩
    else ⟨0,1,0,2,0,2,0,2,0,2,e,2⟩
  pos:=by decide
  legal:=by
    intro s u a b c d e hs hu ha hb hc hd he
    by_cases h:e=0 <;> simp [h,ha,hb,hc,hd,he]

def wipeCfg (T N s i:Nat)(a b c d:Nat→Nat):Config:=
  cfg s 0 i i i i i (mask T i a) (mask T i b) (mask T i c) (mask T i d) (tally T N)

theorem tick (F:Word)(T N i:Nat)(a b c d:Nat→Nat)
    (ga:∀ j,a j < 3)(gb:∀ j,b j < 3)(gc:∀ j,c j < 3)(gd:∀ j,d j < 3)
    (hi:i ≤ N)(hT:i ≤ T):
    step .decision (some (code spec)) F (wipeCfg T N 0 i a b c d)=wipeCfg T N 0 (i+1) a b c d:=by
  unfold wipeCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
    (read_good _ _ (mask_good _ _ _ ga)) (read_good _ _ (mask_good _ _ _ gb))
    (read_good _ _ (mask_good _ _ _ gc)) (read_good _ _ (mask_good _ _ _ gd))
    (read_good _ _ (tally_good _ _))]
  have he:(tally T N).getD i 0≠0:=by
    rw [tally,tab_get _ _ _ hT];unfold tallyAt;split<;>simp [hi]
  simp only [List.getD_eq_getElem?_getD] at he
  simp [spec,he,moveHead,moveInput,mask_step _ _ _ hT]

theorem prefixRun (F:Word)(T N i:Nat)(a b c d:Nat→Nat)
    (ga:∀ j,a j < 3)(gb:∀ j,b j < 3)(gc:∀ j,c j < 3)(gd:∀ j,d j < 3)
    (hi:i ≤ N+1)(hT:i ≤ T):
    iter (step .decision (some (code spec)) F) (wipeCfg T N 0 0 a b c d) i=wipeCfg T N 0 i a b c d:=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [iter,ih (by omega) (by omega),tick _ _ _ _ _ _ _ _ ga gb gc gd (by omega) (by omega)]

theorem finish (F:Word)(T N:Nat)(a b c d:Nat→Nat)
    (ga:∀ j,a j < 3)(gb:∀ j,b j < 3)(gc:∀ j,c j < 3)(gd:∀ j,d j < 3)
    (hT:N+1 ≤ T):
    step .decision (some (code spec)) F (wipeCfg T N 0 (N+1) a b c d)=wipeCfg T N spec.q (N+1) a b c d:=by
  unfold wipeCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
    (read_good _ _ (mask_good _ _ _ ga)) (read_good _ _ (mask_good _ _ _ gb))
    (read_good _ _ (mask_good _ _ _ gc)) (read_good _ _ (mask_good _ _ _ gd))
    (read_good _ _ (tally_good _ _))]
  have he:(tally T N).getD (N+1) 0=0:=by
    rw [tally,tab_get _ _ _ hT];simp [tallyAt,show ¬N+1 ≤ N by omega]
  simp only [List.getD_eq_getElem?_getD] at he
  have hset:(tally T N).set (N+1) 0=tally T N:=by
    simpa only [List.getD_eq_getElem?_getD,he] using PCMRight.set_same (tally T N) (N+1)
  simp [spec,he,hset,moveHead,moveInput]

/-- All four actual workspaces are physically zero after the tally sweep. -/
theorem full (F:Word)(T N:Nat)(A B C D:List Nat)
    (gA:Good A)(gB:Good B)(gC:Good C)(gD:Good D)
    (lA:A.length=T+1)(lB:B.length=T+1)(lC:C.length=T+1)(lD:D.length=T+1)
    (sA:∀ j,N < j→A.getD j 0=0)(sB:∀ j,N < j→B.getD j 0=0)
    (sC:∀ j,N < j→C.getD j 0=0)(sD:∀ j,N < j→D.getD j 0=0)(hT:N+1 ≤ T):
    iter (step .decision (some (code spec)) F) (cfg 0 0 0 0 0 0 0 A B C D (tally T N)) (N+2)=
      cfg spec.q 0 (N+1) (N+1) (N+1) (N+1) (N+1)
        (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T) (tally T N):=by
  let a:=fun j=>A.getD j 0
  let b:=fun j=>B.getD j 0
  let c:=fun j=>C.getD j 0
  let d:=fun j=>D.getD j 0
  have ga:∀ j,a j < 3:=fun j=>read_good _ _ gA
  have gb:∀ j,b j < 3:=fun j=>read_good _ _ gB
  have gc:∀ j,c j < 3:=fun j=>read_good _ _ gC
  have gd:∀ j,d j < 3:=fun j=>read_good _ _ gD
  have h0:wipeCfg T N 0 0 a b c d=cfg 0 0 0 0 0 0 0 A B C D (tally T N):=by
    simp only [wipeCfg,mask_zero]
    rw [show tab T a=A from tab_rebuild T A lA,show tab T b=B from tab_rebuild T B lB,
      show tab T c=C from tab_rebuild T C lC,show tab T d=D from tab_rebuild T D lD]
  rw [←h0,show N+2=N+1+1 by omega,iter,prefixRun _ _ _ _ _ _ _ _ ga gb gc gd (Nat.le_refl _) hT,finish _ _ _ _ _ _ _ ga gb gc gd hT]
  simp [wipeCfg,mask_done T N a sA,mask_done T N b sB,mask_done T N c sC,mask_done T N d sD]

#print axioms full
end ATG.PaperII.PCMRawFrameCleanupWipe
