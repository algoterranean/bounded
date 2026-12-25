import PaperIIConventionalNativeStacks
import PaperIIPCMRawFrameExternal
set_option maxHeartbeats 700000
namespace ATG.PaperII.ConventionalNativeInit
open PaperI.Native PCMDecisionFull
open ConventionalNativeStacks
open PCMClockSplice (Good read_good zeroTape zero_good)
open PNP.TM (bitToSymbol initTape)
open PCMCutoff (iter iter_add iter_shift)

/-- Only the literal initializer rows, later supplied by the actual
controller definition. 0 scans to EOF, 1 pushes backward, 2 and 3
write the two-trit bit, and the left sentinel pops to the entry tag. -/
structure Rules (P:Spec)(entry:Sym→Nat):Prop where
  room : 3<P.q
  scan : ∀ u a b c d e,u<3→P.action 0 u a b c d e=⟨0,2,a,1,b,1,c,1,d,1,e,1⟩
  eof : ∀ a b c d e,P.action 0 3 a b c d e=⟨1,0,a,1,b,1,c,1,d,1,e,1⟩
  push : ∀ (bit:Bool) a b c d e,P.action 1 (if bit then 2 else 1) a b c d e=
    ⟨if bit then 3 else 2,1,a,1,b,1,c,2,d,2,e,1⟩
  put : ∀ (bit:Bool) u a b c d e,P.action (if bit then 3 else 2) u a b c d e=
    ⟨1,0,a,1,b,1,high (bitToSymbol bit),1,low (bitToSymbol bit),1,e,1⟩
  pop : ∀ a b c d e,P.action 1 0 a b c d e=⟨entry (decode c d),1,a,1,b,1,0,0,0,0,e,1⟩

theorem empty_origin (P:Spec)(T:Nat):
    initial .decision (some (code P)) T=frame T 0 0 [] []:=by
  rw [initial_cfg]
  simp [frame,track_nil,zeroTape]

theorem input_live_bound (F:Word)(i:Nat)(hi:i≤F.length):inputSymbol F i<3:=by
  unfold inputSymbol
  by_cases h:i=0
  · simp [h]
  · rw [if_neg h,if_pos hi]
    cases F.getD (i-1) false<;>decide

theorem scan_tick (P:Spec)(entry:Sym→Nat)(R:Rules P entry)(F:Word)(T i:Nat)
    (hi:i≤F.length):
    step .decision (some (code P)) F (frame T 0 i [] [])=frame T 0 (i+1) [] []:=by
  unfold frame
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by have:=R.room;omega)
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (zero_good _))]
  rw [R.scan _ _ _ _ _ _ (input_live_bound F i hi)]
  simp [moveInput,moveHead,Nat.min_eq_right (by omega:i+1≤F.length+1)]

theorem scan_run (P:Spec)(entry:Sym→Nat)(R:Rules P entry)(F:Word)(T i:Nat)
    (hi:i≤F.length+1):
    iter (step .decision (some (code P)) F) (frame T 0 0 [] []) i=frame T 0 i [] []:=by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [iter,ih (by omega),scan_tick P entry R F T i (by omega)]

theorem eof_tick (P:Spec)(entry:Sym→Nat)(R:Rules P entry)(F:Word)(T:Nat):
    step .decision (some (code P)) F (frame T 0 (F.length+1) [] [])=frame T 1 F.length [] []:=by
  unfold frame
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by have:=R.room;omega)
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (zero_good _)),PCMRawFrameExternal.sensor_eof,R.eof]
  simp [moveInput,moveHead,Nat.min_eq_right (by omega:F.length≤F.length+1)]

theorem push_tick (P:Spec)(entry:Sym→Nat)(R:Rules P entry)(F:Word)(T i:Nat)(xs:List Sym)(bit:Bool)
    (hi:i<F.length)(hb:F.getD i false=bit):
    step .decision (some (code P)) F (frame T 1 (i+1) [] xs)=
      leftPending T (if bit then 3 else 2) (i+1) [] xs:=by
  unfold frame leftPending
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by have:=R.room;omega)
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (zero_good _))]
  rw [PCMRawFrameExternal.sensor_live F i hi,hb]
  have ht:Loader.trit bit=(if bit then 2 else 1):=by cases bit<;>rfl
  rw [ht,R.push]
  simp [moveHead,moveInput,Nat.min_eq_right (by omega:i+1≤F.length+1)]

theorem put_tick (P:Spec)(entry:Sym→Nat)(R:Rules P entry)(F:Word)(T i:Nat)(xs:List Sym)(bit:Bool)
    (hi:i<F.length)(hT:xs.length<T):
    step .decision (some (code P)) F (leftPending T (if bit then 3 else 2) (i+1) [] xs)=
      frame T 1 i [] (bitToSymbol bit::xs):=by
  unfold frame leftPending
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by have:=R.room;cases bit<;>simp<;>omega)
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (zero_good _)),R.put]
  simp [moveHead,moveInput,Nat.min_eq_right (by omega:i≤F.length+1),track_push _ _ _ _ hT]

theorem backward (P:Spec)(entry:Sym→Nat)(R:Rules P entry)(F:Word)(T i:Nat)
    (hi:i≤F.length)(hT:F.length≤T):
    iter (step .decision (some (code P)) F)
      (frame T 1 i [] ((F.drop i).map bitToSymbol)) (2*i)=frame T 1 0 [] (F.map bitToSymbol):=by
  induction i with
  | zero=>rfl
  | succ i ih=>
    have hbit:F.getD i false=F[i]:=by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by omega : i<F.length)]
    let xs:List Sym:=(F.drop (i+1)).map bitToSymbol
    have hRoom:xs.length<T:=by simp [xs,List.length_drop];omega
    have hpush:=push_tick P entry R F T i xs F[i] (by omega) hbit
    have hput:=put_tick P entry R F T i xs F[i] (by omega) hRoom
    rw [show 2*(i+1)=2*i+2 by omega,show 2*i+2=2+(2*i) by omega,iter_add]
    change iter (step .decision (some (code P)) F)
      (step .decision (some (code P)) F (step .decision (some (code P)) F
        (frame T 1 (i+1) [] xs))) (2*i)=_
    rw [hpush,hput]
    have hdrop:(F.drop i).map bitToSymbol=bitToSymbol F[i]::xs:=by
      rw [List.drop_eq_getElem_cons (by omega:i<F.length)]
      rfl
    rw [←hdrop,ih (by omega)]

theorem pop_tick (P:Spec)(entry:Sym→Nat)(R:Rules P entry)(F:Word)(T:Nat)(xs:List Sym)
    (hT:xs.length≤T):
    step .decision (some (code P)) F (frame T 1 0 [] xs)=
      frame T (entry (xs.headD .blank)) 0 [] xs.tail:=by
  unfold frame
  rw [step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by have:=R.room;omega)
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (track_good _ _ _ high_bound)) (read_good _ _ (track_good _ _ _ low_bound))
    (read_good _ _ (zero_good _))]
  rw [show inputSymbol F 0=0 by simp [inputSymbol],R.pop]
  rw [decoded_top]
  simp [moveHead,moveInput,track_pop _ _ _ hT,List.length_tail]

theorem init_run (P:Spec)(entry:Sym→Nat)(R:Rules P entry)(F:Word)(T:Nat)
    (hT:F.length≤T):
    iter (step .decision (some (code P)) F) (initial .decision (some (code P)) T) (3*F.length+3)=
      frame T (entry (initTape F).head) 0 (initTape F).left (initTape F).right:=by
  rw [empty_origin,show 3*F.length+3=(F.length+1)+(1+(2*F.length+1)) by omega,iter_add,
    scan_run P entry R F T (F.length+1) (Nat.le_refl _),iter_add]
  rw [show iter (step .decision (some (code P)) F) (frame T 0 (F.length+1) [] []) 1=
    step .decision (some (code P)) F (frame T 0 (F.length+1) [] []) by rfl,eof_tick P entry R F T,iter_add]
  have hb:=backward P entry R F T F.length (Nat.le_refl _) hT
  rw [List.drop_length,List.map_nil] at hb
  rw [hb]
  rw [show iter (step .decision (some (code P)) F) (frame T 1 0 [] (F.map bitToSymbol)) 1=
    step .decision (some (code P)) F (frame T 1 0 [] (F.map bitToSymbol)) by rfl,
    pop_tick P entry R F T _ (by simp;omega)]
  cases F<;>rfl

#print axioms init_run
end ATG.PaperII.ConventionalNativeInit
