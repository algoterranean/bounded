import PaperIIPCMRawFrameCleanupWipe
set_option maxHeartbeats 500000
namespace ATG.PaperII.PCMRawFrameCleanupErase
open PaperI.Native PCMDecisionFull
open PCMRawFrameTally (tally tallyAt tally_good)
open PCMClockSplice (Good read_good zeroTape zero_good)
open KeyMove (tab tab_get tab_set blank_tab)
open PCMCutoff (iter iter_shift)

def remaining (T N i:Nat):List Nat:=tab T (fun j=>if i < j then 0 else tallyAt N j)

theorem remaining_good (T N i:Nat):Good (remaining T N i):=by
  intro a ha
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp ha
  split
  · decide
  · unfold tallyAt
    split
    · decide
    · split <;> decide

theorem remaining_initial (T N:Nat):remaining T N (N+1)=tally T N:=by
  unfold remaining tally
  apply congrArg (tab T)
  funext j
  by_cases h:N+1 < j
  · simp [h,tallyAt,show j≠0 by omega,show ¬j ≤ N by omega]
  · simp [h]

theorem remaining_erase (T N i:Nat)(hi:i+1 ≤ T):
    (remaining T N (i+1)).set (i+1) 0=remaining T N i:=by
  rw [remaining,tab_set _ _ _ _ hi]
  unfold remaining
  apply congrArg (tab T)
  funext j
  by_cases he:j=i+1
  · subst j;simp
  · by_cases hj:i < j
    · simp [he,hj,show i+1 < j by omega]
    · simp [he,hj,show ¬i+1 < j by omega]

theorem remaining_done (T N:Nat):(remaining T N 0).set 0 0=zeroTape T:=by
  rw [remaining,tab_set _ _ _ _ (Nat.zero_le _),zeroTape,←blank_tab]
  apply congrArg (tab T)
  funext j
  by_cases h:j=0 <;> simp [h,tallyAt,show 0 < j ↔ j≠0 by omega]

/-- Physically erase the tally backwards, simultaneously returning all
five work heads to their true origins. Stop by the actual origin marker. -/
def spec:Spec where
  q:=1
  action:=fun _ _ a b c d e=>
    let m:=if e=1 then 1 else 0
    ⟨if e=1 then 1 else 0,1,a,m,b,m,c,m,d,m,0,m⟩
  pos:=by decide
  legal:=by
    intro s u a b c d e hs hu ha hb hc hd he
    by_cases h:e=1<;>simp [h,ha,hb,hc,hd,he]

def eraseCfg (T N s i:Nat):Config:=
  cfg s 0 i i i i i (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T) (remaining T N i)

theorem full (F:Word)(T N i:Nat)(hi:i ≤ T):
    iter (step .decision (some (code spec)) F) (eraseCfg T N 0 i) (i+1)=
      cfg spec.q 0 0 0 0 0 0 (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T):=by
  induction i with
  | zero=>
    simp only [iter]
    unfold eraseCfg
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
      (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))
      (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))
      (read_good _ _ (remaining_good _ _ _))]
    have he:(remaining T N 0).getD 0 0=1:=by rw [remaining,tab_get _ _ _ (by omega)];simp [tallyAt]
    simp only [List.getD_eq_getElem?_getD] at he
    simp [spec,he,moveHead,moveInput,remaining_done]
  | succ i ih=>
    have hstep:step .decision (some (code spec)) F (eraseCfg T N 0 (i+1))=eraseCfg T N 0 i:=by
      unfold eraseCfg
      rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide)
        (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))
        (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))
        (read_good _ _ (remaining_good _ _ _))]
      have he:(remaining T N (i+1)).getD (i+1) 0≠1:=by
        rw [remaining,tab_get _ _ _ hi];simp [tallyAt];split<;>decide
      simp only [List.getD_eq_getElem?_getD] at he
      simp [spec,he,moveHead,moveInput,remaining_erase _ _ _ hi]
    rw [iter_shift,hstep,ih (by omega)]

theorem from_wipe (F:Word)(T N:Nat)(hT:N+1 ≤ T):
    iter (step .decision (some (code spec)) F)
      (cfg 0 0 (N+1) (N+1) (N+1) (N+1) (N+1)
        (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T) (tally T N)) (N+2)=
      cfg spec.q 0 0 0 0 0 0 (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T) (zeroTape T):=by
  simpa [eraseCfg,remaining_initial] using full F T N (N+1) hT

#print axioms full
#print axioms from_wipe
end ATG.PaperII.PCMRawFrameCleanupErase
