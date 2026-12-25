import PaperIIPCMRawFrameCertHeader
import PaperIIPCMRawFrameLiteral
set_option maxHeartbeats 500000
namespace ATG.PaperII.PCMRawFrameOrigins
open PaperI.Native PCMDecisionFull
open PCMClockSplice (Good read_good zeroTape zero_good)
open PCMRawFrameExternal (dataCfg dataTape dataAt data_good)
open PCMRawFrameCertHeader (markerTape marker_good certTape cert_good)
open KeyMove (tab tab_set tab_get blank_tab)
open PCMCutoff (iter iter_add)

theorem marker_eq (T:Nat):markerTape T=SourceVirtualInput.originTape T:=by
  apply List.ext_getElem?
  intro j
  cases j with
  | zero=>simp [markerTape,tab,SourceVirtualInput.originTape,List.getElem?_range]
  | succ j=>
    by_cases h:j<T
    · simp [markerTape,tab,SourceVirtualInput.originTape,List.getElem?_range,List.getElem?_replicate,show j+1<T+1 by omega,h]
    · simp [markerTape,tab,SourceVirtualInput.originTape,List.getElem?_range,List.getElem?_replicate,show ¬j+1<T+1 by omega,h]

theorem mark_zero (T:Nat):(zeroTape T).set 0 1=markerTape T:=by
  rw [zeroTape,←blank_tab,tab_set _ _ _ _ (Nat.zero_le _)]
  rfl

theorem clear_zero (T:Nat):(markerTape T).set 0 0=zeroTape T:=by
  rw [markerTape,tab_set _ _ _ _ (Nat.zero_le _),zeroTape,←blank_tab]
  apply congrArg (tab T)
  funext j
  by_cases h:j=0 <;> simp [h]

theorem blank_data (T:Nat):dataTape T []=zeroTape T:=by
  rw [dataTape,zeroTape,←blank_tab]
  apply congrArg (tab T)
  funext j
  by_cases h:j=0 <;> simp [dataAt,h,Comparator.symbol]

def startSpec:Spec where
  q:=1
  action:=fun _ _ _ b c _ e=>⟨1,1,1,1,b,1,c,2,1,2,e,1⟩
  pos:=by decide
  legal:=by intros; simp_all

theorem start (F cert:Word)(T:Nat):
    step .decision (some (code startSpec)) F (KeyMove.initialCfg cert [] T)=
      dataCfg T startSpec.q 0 [] (markerTape T) (certTape T cert) (markerTape T) (zeroTape T):=by
  have h0:KeyMove.initialCfg cert [] T=cfg 0 0 0 0 0 0 0 (zeroTape T) (certTape T cert) (zeroTape T) (zeroTape T) (zeroTape T):=by
    simp [KeyMove.initialCfg,KeyMove.cfg,certTape,cfg,zeroTape,←blank_tab]
    apply congrArg (tab T)
    funext j
    simp [Comparator.symbol]
  rw [h0,step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (zero_good _)) (read_good _ _ (cert_good _ _)) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _))]
  simp [startSpec,moveInput,moveHead,dataCfg,mark_zero,blank_data]

/-- After actual cert copy (source erased), rewind its head and physical
scratch head to their origin then clear scratch marker. -/
def rewindAB:Spec where
  q:=1
  action:=fun _ _ a b c d e=>⟨if a=1 then 1 else 0,1,if a=1 then 0 else a,if a=1 then 1 else 0,b,if a=1 then 1 else 0,c,1,d,1,e,1⟩
  pos:=by decide
  legal:=by intro s u a b c d e hs hu ha hb hc hd he; by_cases h:a=1 <;> simp [h,ha,hb,hc,hd,he]

def abCfg (T s i:Nat)(out:Word):Config:=
  cfg s 0 i i (out.length+1) (out.length+1) 0 (markerTape T) (zeroTape T) (dataTape T out) (markerTape T) (zeroTape T)

theorem abRewind (F out:Word)(T i:Nat)(hi:i≤T):
    iter (step .decision (some (code rewindAB)) F) (abCfg T 0 i out) (i+1)=
      dataCfg T rewindAB.q 0 out (zeroTape T) (zeroTape T) (markerTape T) (zeroTape T):=by
  induction i with
  | zero=>
    simp only [Nat.zero_add,iter]
    unfold abCfg dataCfg
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (marker_good _)) (read_good _ _ (zero_good _)) (read_good _ _ (data_good _ _)) (read_good _ _ (marker_good _)) (read_good _ _ (zero_good _))]
    rw [marker_eq]
    simp [rewindAB,SourceVirtualInput.originTape,moveInput,moveHead,zeroTape,List.replicate_succ]
  | succ i ih=>
    have hstep:step .decision (some (code rewindAB)) F (abCfg T 0 (i+1) out)=abCfg T 0 i out:=by
      unfold abCfg
      rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (marker_good _)) (read_good _ _ (zero_good _)) (read_good _ _ (data_good _ _)) (read_good _ _ (marker_good _)) (read_good _ _ (zero_good _))]
      have hmarker:(markerTape T).getD (i+1) 0=0:=by rw [marker_eq,SourceVirtualInput.marker_at];simp
      simp only [List.getD_eq_getElem?_getD] at hmarker
      have hS:(markerTape T).set (i+1) 0=markerTape T:=by simpa only [List.getD_eq_getElem?_getD,hmarker] using PCMRight.set_same (markerTape T) (i+1)
      simp [rewindAB,hmarker,hS,moveInput,moveHead]
    rw [show i+1+1=1+(i+1) by omega,iter_add]
    rw [show iter (step .decision (some (code rewindAB)) F) (abCfg T 0 (i+1) out) 1=step .decision (some (code rewindAB)) F (abCfg T 0 (i+1) out) by rfl]
    rw [hstep,ih (by omega)]

/-- Physically rewind virtual input and origin heads together. -/
def rewindCD:Spec where
  q:=1
  action:=fun _ _ a b c d e=>⟨if d=1 then 1 else 0,1,a,1,b,1,c,if d=1 then 1 else 0,d,if d=1 then 1 else 0,e,1⟩
  pos:=by decide
  legal:=by intro s u a b c d e hs hu ha hb hc hd he; by_cases h:d=1 <;> simp [h,ha,hb,hc,hd,he]

def cdCfg (T s i:Nat)(out:Word):Config:=
  cfg s 0 0 0 i i 0 (zeroTape T) (zeroTape T) (dataTape T out) (markerTape T) (zeroTape T)

theorem cdRewind (F out:Word)(T i:Nat):
    iter (step .decision (some (code rewindCD)) F) (cdCfg T 0 i out) (i+1)=cdCfg T rewindCD.q 0 out:=by
  induction i with
  | zero=>
    simp only [Nat.zero_add,iter]
    unfold cdCfg
    rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _)) (read_good _ _ (data_good _ _)) (read_good _ _ (marker_good _)) (read_good _ _ (zero_good _))]
    rw [marker_eq]
    simp [rewindCD,SourceVirtualInput.originTape,moveInput,moveHead]
  | succ i ih=>
    have hs:step .decision (some (code rewindCD)) F (cdCfg T 0 (i+1) out)=cdCfg T 0 i out:=by
      unfold cdCfg
      rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (zero_good _)) (read_good _ _ (zero_good _)) (read_good _ _ (data_good _ _)) (read_good _ _ (marker_good _)) (read_good _ _ (zero_good _))]
      rw [marker_eq]
      simp [rewindCD,SourceVirtualInput.originTape,moveInput,moveHead]
    rw [show i+1+1=1+(i+1) by omega,iter_add]
    rw [show iter (step .decision (some (code rewindCD)) F) (cdCfg T 0 (i+1) out) 1=step .decision (some (code rewindCD)) F (cdCfg T 0 (i+1) out) by rfl]
    rw [hs,ih]

#print axioms start
#print axioms abRewind
#print axioms cdRewind
end ATG.PaperII.PCMRawFrameOrigins
