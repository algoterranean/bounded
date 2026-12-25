import PaperIIPCMVerifyLoadData
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyLoadFinish
open PaperI.Native PaperI.NativeSATTape
open PCMVerifyLoadCode
open PCMVerifyLoadData (dataLoaded)
open PCMDecisionTwin (cfg code)
open PCMRight (tape tape_read set_same)
open PCMClockSplice (zeroTape zero_good read_good)
open PCMVerifyMonitor (markerTape marker_read marker_good)
open PCMCutoff (iter iter_add)

def H (a : Bits) := 2*a.length+2

theorem head_room (a F : Bits) : H a≤(wire a F).length+1:=by unfold H;rw [wire_len];omega

theorem beginClear (a F : Bits) (T : Nat) :
    step .decision (some (code spec)) (wire a F)
      (cfg T 2 (H a) (a.length+1) 0 (tapeWord T a) (tape T a.length))=
      cfg T 3 (H a) (a.length+1) 1 (tapeWord T a) (cleared T a.length 1) := by
  have hv:(tape T a.length).getD 0 0=2:=by rw [tape_read _ _ _ (by omega)];rfl
  rw [rawStep _ _ _ _ _ _ _ _ (by decide) (tape_good _ _ _) (by rw [hv];decide),hv]
  have hc:(tape T a.length).set 0 0=cleared T a.length 1:=by rw [←clear_zero,clear_step _ _ _ (by omega)]
  simp [action,moveInput,moveHead,set_same,hc,Nat.min_eq_right (head_room a F)]

theorem clearStep (a F : Bits) (T r : Nat) (hr:0<r) (hr':r≤a.length) (hT:a.length<T) :
    step .decision (some (code spec)) (wire a F)
      (cfg T 3 (H a) (a.length+1) r (tapeWord T a) (cleared T a.length r))=
      cfg T 3 (H a) (a.length+1) (r+1) (tapeWord T a) (cleared T a.length (r+1)) := by
  have hv:(cleared T a.length r).getD r 0=1:=by
    rw [clear_read _ _ _ _ (by omega)]
    simp [show r≠0 by omega,hr']
  rw [rawStep _ _ _ _ _ _ _ _ (by decide) (tape_good _ _ _) (by rw [hv];decide),hv]
  simp [action,moveInput,moveHead,set_same,clear_step T a.length r (by omega),Nat.min_eq_right (head_room a F)]

theorem clearScan (a F : Bits) (T i : Nat) (hi:i≤a.length) (hT:a.length<T) :
    run (wire a F) (cfg T 3 (H a) (a.length+1) 1 (tapeWord T a) (cleared T a.length 1)) i=
      cfg T 3 (H a) (a.length+1) (i+1) (tapeWord T a) (cleared T a.length (i+1)) := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change step .decision (some (code spec)) (wire a F) (run (wire a F) _ i)=_
    rw [ih (by omega)]
    exact clearStep a F T (i+1) (by omega) hi hT

theorem finishClear (a F : Bits) (T : Nat) (hT:a.length<T) :
    step .decision (some (code spec)) (wire a F)
      (cfg T 3 (H a) (a.length+1) (a.length+1) (tapeWord T a) (cleared T a.length (a.length+1)))=
      cfg T 4 (H a) a.length a.length (tapeWord T a) (zeroTape T) := by
  rw [clear_all _ _ hT]
  have hv:(zeroTape T).getD (a.length+1) 0=0:=by simp [zeroTape]
  have hset:(zeroTape T).set (a.length+1) 0=zeroTape T:=by rw [←hv,set_same]
  rw [rawStep _ _ _ _ _ _ _ _ (by decide) (tape_good _ _ _) (by rw [hv];decide),hv]
  simp [action,moveInput,moveHead,set_same,hset,Nat.min_eq_right (head_room a F)]

theorem markFinal (a F : Bits) (T : Nat) (hT:a.length<T) :
    step .decision (some (code spec)) (wire a F)
      (cfg T 4 (H a) a.length a.length (tapeWord T a) (zeroTape T))=
      cfg T 5 (H a) a.length a.length (tapeWord T a) (markerTape T a.length) := by
  rw [rawStep _ _ _ _ _ _ _ _ (by decide) (tape_good _ _ _) (read_good _ _ (zero_good _))]
  simp [action,moveInput,moveHead,set_same,marker_set T a.length (by omega),Nat.min_eq_right (head_room a F)]

theorem rewindStep (a F : Bits) (T k : Nat) (hk:0<k) (hk':k≤a.length) :
    step .decision (some (code spec)) (wire a F)
      (cfg T 5 (H a) k k (tapeWord T a) (markerTape T a.length))=
      cfg T 5 (H a) (k-1) (k-1) (tapeWord T a) (markerTape T a.length) := by
  have hw:(tapeWord T a).getD k 0≠0:=by have :=tape_positive T a k hk hk';omega
  have hw':(tapeWord T a)[k]?.getD 0≠0:=by simpa only [List.getD_eq_getElem?_getD] using hw
  rw [rawStep _ _ _ _ _ _ _ _ (by decide) (tape_good _ _ _) (read_good _ _ (marker_good _ _))]
  simp [action,hw,hw',moveInput,moveHead,set_same,Nat.min_eq_right (head_room a F)]

theorem rewindFinish (a F : Bits) (T k : Nat) (hk:k≤a.length) :
    run (wire a F) (cfg T 5 (H a) k k (tapeWord T a) (markerTape T a.length)) (k+1)=
      cfg T q (H a) 0 0 (tapeWord T a) (markerTape T a.length) := by
  induction k with
  | zero=>
    have he:=rawStep (wire a F) T 5 (H a) 0 0 (tapeWord T a) (markerTape T a.length)
      (by decide) (tape_good _ _ _) (read_good _ _ (marker_good _ _))
    simpa [run,iter,action,tape_origin,tapeWord,moveInput,moveHead,set_same,Nat.min_eq_right (head_room a F)] using he
  | succ k ih=>
    rw [show k+1+1=1+(k+1) by omega,run_add]
    have he:=rewindStep a F T (k+1) (by omega) hk
    have he':run (wire a F) (cfg T 5 (H a) (k+1) (k+1) (tapeWord T a) (markerTape T a.length)) 1=
      cfg T 5 (H a) k k (tapeWord T a) (markerTape T a.length):=by simpa [run,iter] using he
    rw [he']
    exact ih (by omega)

/-- Complete actual assignment loader. Exactly 4|a|+6 physical native
steps, and both actual heads are at origin; input remains at the real
beginning of the formula suffix. The width tape has precisely one
marked cell, including origin when a is empty. -/
theorem loaded (a F : Bits) (T : Nat) (hT:a.length<T) :
    run (wire a F) (initial .decision (some (code spec)) T) (4*a.length+6)=
      cfg T q (H a) 0 0 (tapeWord T a) (markerTape T a.length) := by
  let n:=a.length
  rw [show 4*a.length+6=(1+(n+(1+n)))+(1+(n+(1+(1+(n+1))))) by dsimp [n];omega,
    run_add,dataLoaded a F T hT]
  change run (wire a F) (cfg T 2 (H a) (a.length+1) 0 (tapeWord T a) (tape T a.length)) _=_
  rw [run_add]
  have h0:run (wire a F) (cfg T 2 (H a) (a.length+1) 0 (tapeWord T a) (tape T a.length)) 1=
      cfg T 3 (H a) (a.length+1) 1 (tapeWord T a) (cleared T a.length 1):=by simpa [run,iter] using beginClear a F T
  rw [h0,run_add,clearScan a F T a.length (by omega) hT,run_add]
  have h1:run (wire a F) (cfg T 3 (H a) (a.length+1) (a.length+1) (tapeWord T a) (cleared T a.length (a.length+1))) 1=
      cfg T 4 (H a) a.length a.length (tapeWord T a) (zeroTape T):=by simpa [run,iter] using finishClear a F T hT
  rw [h1,run_add]
  have h2:run (wire a F) (cfg T 4 (H a) a.length a.length (tapeWord T a) (zeroTape T)) 1=
      cfg T 5 (H a) a.length a.length (tapeWord T a) (markerTape T a.length):=by simpa [run,iter] using markFinal a F T hT
  rw [h2,rewindFinish a F T a.length (by omega)]

#print axioms clearScan
#print axioms rewindFinish
#print axioms loaded
end ATG.PaperII.PCMVerifyLoadFinish
