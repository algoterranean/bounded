import PaperIIPCMRawFrameOrigins
set_option maxHeartbeats 400000
namespace ATG.PaperII.PCMRawFrameTally
open PaperI.Native PCMDecisionFull
open PCMRawFrameOrigins (cdCfg marker_eq mark_zero)
open PCMRawFrameExternal (dataTape data_good)
open PCMRawFrameCertHeader (markerTape marker_good)
open PCMClockSplice (Good read_good zeroTape zero_good)
open KeyMove (tab tab_get tab_set)
open PCMCutoff (iter iter_add)

def tallyAt (N j:Nat):Nat:=if j=0 then 1 else if j≤N then 2 else 0
def tally (T N:Nat):List Nat:=tab T (tallyAt N)
theorem tally_good (T N:Nat):Good (tally T N):=by
  intro a ha
  obtain ⟨j,_,rfl⟩:=List.mem_map.mp ha
  unfold tallyAt
  split
  · decide
  · split <;> decide

theorem tally_zero (T:Nat):tally T 0=markerTape T:=by
  unfold tally markerTape
  apply congrArg (tab T)
  funext j
  by_cases h:j=0 <;> simp [tallyAt,h]

theorem tally_append (T N:Nat)(h:N+1≤T):
    (tally T N).set (N+1) 2=tally T (N+1):=by
  rw [tally,tab_set _ _ _ _ h]
  unfold tally
  apply congrArg (tab T)
  funext j
  by_cases h0:j=0
  · simp [tallyAt,h0]
  · by_cases he:j=N+1
    · subst j;simp [tallyAt]
    · by_cases hj:j≤N
      · simp [he,tallyAt,h0,hj,show j≤N+1 by omega]
      · simp [he,tallyAt,h0,hj,show ¬j≤N+1 by omega]

/-- Actual clock seed: origin marker on work tape4, then simultaneous
rewind of virtual input/origin while counting each traversed cell. No
fixed high-degree state count. -/
def seedSpec:Spec where
  q:=2
  action:=fun s _ a b c d e=>
    if s=0 then ⟨1,1,a,1,b,1,c,1,d,1,1,2⟩
    else ⟨if d=1 then 2 else 1,1,a,1,b,1,c,if d=1 then 1 else 0,d,if d=1 then 1 else 0,
      if d=1 then e else 2,if d=1 then 1 else 2⟩
  pos:=by decide
  legal:=by
    intro s u a b c d e hs hu ha hb hc hd he
    by_cases h:s=0 <;> by_cases hz:d=1 <;> simp [h,hz,ha,hb,hc,hd,he]

def seedCfg (T s i n:Nat)(w:Word):Config:=
  cfg s 0 0 0 i i (n+1) (zeroTape T) (zeroTape T) (dataTape T w) (markerTape T) (tally T n)

theorem seed_start (F w:Word)(T i:Nat):
    step .decision (some (code seedSpec)) F (cdCfg T 0 i w)=seedCfg T 1 i 0 w:=by
  unfold cdCfg seedCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _)) (read_good _ _ (data_good _ _)) (read_good _ _ (marker_good _)) (read_good _ _ (zero_good _))]
  simp [seedSpec,moveInput,moveHead,tally_zero,mark_zero]

theorem seed_tick (F w:Word)(T i n:Nat)(h:n+1≤T):
    step .decision (some (code seedSpec)) F (seedCfg T 1 (i+1) n w)=seedCfg T 1 i (n+1) w:=by
  unfold seedCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _)) (read_good _ _ (data_good _ _)) (read_good _ _ (marker_good _)) (read_good _ _ (tally_good _ _))]
  rw [marker_eq]
  simp [seedSpec,SourceVirtualInput.originTape,moveInput,moveHead,tally_append _ _ h]

theorem seed_end (F w:Word)(T n:Nat):
    step .decision (some (code seedSpec)) F (seedCfg T 1 0 n w)=seedCfg T seedSpec.q 0 n w:=by
  unfold seedCfg
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _)) (read_good _ _ (data_good _ _)) (read_good _ _ (marker_good _)) (read_good _ _ (tally_good _ _))]
  rw [marker_eq]
  simp [seedSpec,SourceVirtualInput.originTape,moveInput,moveHead]

theorem seed_rewind (F w:Word)(T i n:Nat)(h:n+i≤T):
    iter (step .decision (some (code seedSpec)) F) (seedCfg T 1 i n w) (i+1)=seedCfg T seedSpec.q 0 (n+i) w:=by
  induction i generalizing n with
  | zero=>simpa [iter] using seed_end F w T n
  | succ i ih=>
    rw [PCMCutoff.iter_shift,seed_tick _ _ _ _ _ (by omega),ih _ (by omega)]
    congr 1 <;> omega

theorem seed_full (F w:Word)(T i:Nat)(h:i≤T):
    iter (step .decision (some (code seedSpec)) F) (cdCfg T 0 i w) (i+2)=seedCfg T seedSpec.q 0 i w:=by
  rw [show i+2=1+(i+1) by omega,iter_add]
  rw [show iter (step .decision (some (code seedSpec)) F) (cdCfg T 0 i w) 1=step .decision (some (code seedSpec)) F (cdCfg T 0 i w) by rfl,seed_start,seed_rewind _ _ _ _ _ (by omega)]
  simp

#print axioms tally_append
#print axioms seed_full
end ATG.PaperII.PCMRawFrameTally
