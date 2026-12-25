import PaperIIPCMVerifyLoadCode
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyLoadData
open PaperI.Native PaperI.NativeSATTape
open PCMVerifyLoadCode
open PCMDecisionTwin (cfg code)
open PCMRight (tape tape_read tape_init tape_push set_same)
open PCMClockSplice (zeroTape zero_good read_good)
open PCMCutoff (iter iter_add)

theorem get_header (a F : Bits) (i : Nat) (hi:i<a.length) :
    inputSymbol (wire a F) (i+1)=2 := by
  have hlen:i+1≤(wire a F).length:=by rw [wire_len];omega
  unfold inputSymbol
  simp only [show i+1≠0 by omega,if_false,hlen,if_true,Nat.add_sub_cancel]
  have h: (wire a F).getD i false=true:=by
    unfold wire
    simp only [List.getD_eq_getElem?_getD]
    rw [show List.replicate a.length true++[false]++a++F=
      List.replicate a.length true++([false]++a++F) by simp [List.append_assoc]]
    rw [List.getElem?_append_left (by simpa using hi),List.getElem?_replicate]
    simp [hi]
  rw [h];rfl

theorem get_delim (a F : Bits) : inputSymbol (wire a F) (a.length+1)=1 := by
  have hlen:a.length+1≤(wire a F).length:=by rw [wire_len];omega
  unfold inputSymbol
  simp only [show a.length+1≠0 by omega,if_false,hlen,if_true,Nat.add_sub_cancel]
  have h:(wire a F).getD a.length false=false:=by
    unfold wire
    simp only [List.getD_eq_getElem?_getD]
    rw [show List.replicate a.length true++[false]++a++F=
      List.replicate a.length true++([false]++a++F) by simp [List.append_assoc]]
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [h];rfl

theorem get_data (a F : Bits) (k : Nat) (hk:k<a.length) :
    inputSymbol (wire a F) (a.length+k+2)=digit a[k] := by
  have hlen:a.length+k+2≤(wire a F).length:=by rw [wire_len];omega
  unfold inputSymbol
  simp only [show a.length+k+2≠0 by omega,if_false,hlen,if_true]
  have h:(wire a F).getD (a.length+k+2-1) false=a[k]:=by
    unfold wire
    simp only [List.getD_eq_getElem?_getD]
    rw [show List.replicate a.length true++[false]++a++F=
       (List.replicate a.length true++[false])++(a++F) by simp [List.append_assoc]]
    rw [List.getElem?_append_right (by simp),show (a.length+k+2-1)-
      (List.replicate a.length true++[false]).length=k by simp,
      List.getElem?_append_left hk,List.getElem?_eq_getElem hk]
    rfl
  rw [h];rfl

theorem start (F : Bits) (T : Nat) :
    step .decision (some (code spec)) F (initial .decision (some (code spec)) T)=
      cfg T 1 1 1 1 (zeroTape T) (tape T 0) := by
  rw [PCMDecisionTwin.initial_cfg]
  have hw:(List.replicate (T+1) 0).getD 0 0<3:=by simp
  rw [rawStep _ _ _ _ _ _ _ _ (by decide) hw hw]
  simp [action,q,inputSymbol,moveInput,moveHead,tape_init,zeroTape]

theorem headerStep (a F : Bits) (T i : Nat) (hi:i<a.length) (hT:a.length<T) :
    step .decision (some (code spec)) (wire a F)
      (cfg T 1 (i+1) 1 (i+1) (zeroTape T) (tape T i))=
      cfg T 1 (i+2) 1 (i+2) (zeroTape T) (tape T (i+1)) := by
  have hv:(tape T i).getD (i+1) 0=0:=by rw [tape_read _ _ _ (by omega)];simp
  rw [rawStep _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (zero_good _)) (by rw [hv];decide),
    get_header _ _ _ hi,hv]
  simp [action,q,moveInput,moveHead,tape_push T i (by omega),Nat.min_eq_right (show i+2≤(wire a F).length+1 by rw [wire_len];omega),set_same]

theorem headerScan (a F : Bits) (T i : Nat) (hi:i≤a.length) (hT:a.length<T) :
    run (wire a F) (cfg T 1 1 1 1 (zeroTape T) (tape T 0)) i=
      cfg T 1 (i+1) 1 (i+1) (zeroTape T) (tape T i) := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    change step .decision (some (code spec)) (wire a F) (run (wire a F) _ i)=_
    rw [ih (by omega)]
    exact headerStep a F T i (by omega) hT

theorem delimiter (a F : Bits) (T : Nat) (hT:a.length<T) :
    step .decision (some (code spec)) (wire a F)
      (cfg T 1 (a.length+1) 1 (a.length+1) (zeroTape T) (tape T a.length))=
      cfg T 2 (a.length+2) 1 a.length (tapeWord T []) (tape T a.length) := by
  have hv:(tape T a.length).getD (a.length+1) 0=0:=by rw [tape_read _ _ _ (by omega)];simp
  rw [rawStep _ _ _ _ _ _ _ _ (by decide) (read_good _ _ (zero_good _)) (by rw [hv];decide),
    get_delim]
  simp [action,tapeWord_empty,moveInput,moveHead,set_same,Nat.min_eq_right (show a.length+2≤(wire a F).length+1 by rw [wire_len];omega)]

theorem payloadStep (a F : Bits) (T k : Nat) (hk:k<a.length) (hT:a.length<T) :
    step .decision (some (code spec)) (wire a F)
      (cfg T 2 (a.length+k+2) (k+1) (a.length-k) (tapeWord T (a.take k)) (tape T a.length))=
      cfg T 2 (a.length+k+3) (k+2) (a.length-(k+1)) (tapeWord T (a.take (k+1))) (tape T a.length) := by
  have hv:(tape T a.length).getD (a.length-k) 0=1:=by
    rw [tape_read _ _ _ (by omega)]
    simp [show a.length-k≠0 by omega,show a.length-k≤a.length by omega]
  have hA:(a.take k).length=k:=by simp [Nat.min_eq_left (by omega : k≤a.length)]
  have hset:(tapeWord T (a.take k)).set (k+1) (digit a[k])=tapeWord T (a.take (k+1)):=by
    have h:=tape_set_bit T (a.take k) a[k] (by omega)
    rw [hA,←List.take_succ_eq_append_getElem hk] at h
    exact h
  rw [rawStep _ _ _ _ _ _ _ _ (by decide) (tape_good _ _ _) (by rw [hv];decide),get_data _ _ _ hk,hv]
  have hmove:a.length-k-1=a.length-(k+1):=by omega
  have hBset:(tape T a.length).set (a.length-k) 1=tape T a.length:=by rw [←hv,set_same]
  cases hb:a[k]
  all_goals simp [digit,bitNat,hb] at hset
  all_goals simp [action,digit,bitNat,hb,moveInput,moveHead,hmove,set_same,hset,hBset,
    Nat.min_eq_right (show a.length+k+3≤(wire a F).length+1 by rw [wire_len];omega)]

theorem payloadScan (a F : Bits) (T k : Nat) (hk:k≤a.length) (hT:a.length<T) :
    run (wire a F) (cfg T 2 (a.length+2) 1 a.length (tapeWord T []) (tape T a.length)) k=
      cfg T 2 (a.length+k+2) (k+1) (a.length-k) (tapeWord T (a.take k)) (tape T a.length) := by
  induction k with
  | zero=>rfl
  | succ k ih=>
    change step .decision (some (code spec)) (wire a F) (run (wire a F) _ k)=_
    rw [ih (by omega)]
    simpa [Nat.add_assoc,Nat.add_comm 1 2] using payloadStep a F T k (by omega) hT

/-- Actual pair loader prefix reads only the real unary header and
literal assignment, leaving the actual formula suffix at input head. -/
theorem dataLoaded (a F : Bits) (T : Nat) (hT:a.length<T) :
    run (wire a F) (initial .decision (some (code spec)) T) (1+(a.length+(1+a.length)))=
      cfg T 2 (2*a.length+2) (a.length+1) 0 (tapeWord T a) (tape T a.length) := by
  rw [run_add]
  have hs:run (wire a F) (initial .decision (some (code spec)) T) 1=
      cfg T 1 1 1 1 (zeroTape T) (tape T 0):=by simpa [run,iter] using start (wire a F) T
  rw [hs,run_add,headerScan a F T a.length (by omega) hT,run_add]
  have hd:run (wire a F) (cfg T 1 (a.length+1) 1 (a.length+1) (zeroTape T) (tape T a.length)) 1=
      cfg T 2 (a.length+2) 1 a.length (tapeWord T []) (tape T a.length):=by simpa [run,iter] using delimiter a F T hT
  rw [hd,payloadScan a F T a.length (by omega) hT]
  simp [Nat.two_mul]

#print axioms get_data
#print axioms headerScan
#print axioms payloadScan
#print axioms dataLoaded
end ATG.PaperII.PCMVerifyLoadData
