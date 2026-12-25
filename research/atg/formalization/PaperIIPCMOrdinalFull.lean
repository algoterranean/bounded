import PaperIIPCMOrdinalCarry
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMOrdinalFull
open PaperI.Native PCMKernelClosure
open PCMEnum (wordAt wordAt_length)
open PaperI.NativeSATTape PaperI.NativeSATCarry
open PCMCounter (cfg code)
open PCMOrdinalCode
open PCMOrdinalCarry (counterStep)
open PCMRight (set_same)
open PCMClockSplice (zeroTape)
open PCMCutoff (iter)

theorem startCounter (F : Bits) (T : Nat) (hT:0<T) :
    run F (initial .search (some (code spec)) T) 2=
      cfg T 2 1 0 (tapeWord T [true]) [] := by
  rw [PCMCounter.initial_cfg]
  have h0:=rawStep F T 0 0 0 (List.replicate (T+1) 0) [] (by decide) (by simp)
  have h0':run F (cfg T 0 0 0 (zeroTape T) []) 1=cfg T 1 1 1 (zeroTape T) []:=by
    simpa [run,iter,action,zeroTape,moveInput,moveHead,appendAction] using h0
  have h1:=rawStep F T 1 1 1 (tapeWord T []) [] (by decide) (tape_good _ _ _)
  have hset:=PCMVerifyLoadCode.tape_set_bit T [] true (by simpa using hT)
  rw [PCMVerifyLoadCode.tapeWord_empty] at h1 hset
  change (zeroTape T).set 1 2=tapeWord T [true] at hset
  have h1':run F (cfg T 1 1 1 (zeroTape T) []) 1=cfg T 2 1 0 (tapeWord T [true]) []:=by
    have hr:1≤F.length+1:=by omega
    simpa [run,iter,action,moveInput,moveHead,appendAction,Nat.min_eq_right hr,hset] using h1
  change run F (cfg T 0 0 0 (zeroTape T) []) (1+1)=_
  rw [run_add,h0',h1']

/-- Counter chronology over every literal input bit. The counter is
exactly mark(wordAt i), not a guessed binary enumeration string. -/
theorem countRun (F : Bits) (T i : Nat) (hi:i≤F.length) (hT:F.length+1<T) :
    ∃ t ≤ i*(2*F.length+6),run F (cfg T 2 1 0 (tapeWord T [true]) []) t=
      cfg T 2 (i+1) 0 (tapeWord T (mark (wordAt i))) [] := by
  induction i with
  | zero=>exact ⟨0,by simp,rfl⟩
  | succ i ih=>
    obtain ⟨t,ht,hr⟩:=ih (by omega)
    have hlen:(mark (wordAt i)).length ≤ i+1:=by simpa [mark] using Nat.add_le_add_right (wordAt_length i) 1
    obtain ⟨u,hu,huR⟩:=counterStep F T (i+1) (mark (wordAt i)) (by omega) hi (by omega)
    refine ⟨t+u,?_,?_⟩
    · rw [Nat.succ_mul];omega
    · rw [run_add,hr,huR,bump_wordAt]

theorem enterEmit (F : Bits) (T : Nat) (a : Bits) :
    step .search (some (code spec)) F (cfg T 2 (F.length+1) 0 (tapeWord T a) [])=
      cfg T 5 (F.length+1) 1 (tapeWord T a) [] := by
  have h:=rawStep F T 2 (F.length+1) 0 (tapeWord T a) [] (by decide) (tape_good _ _ _)
  rw [input_at_end] at h
  simpa [action,tape_origin,tapeWord,moveInput,moveHead,appendAction] using h

theorem readFirst (F : Bits) (T h : Nat) (b : Bool) (rest : Bits) (hh:h≤F.length+1) :
    step .search (some (code spec)) F (cfg T 5 h 1 (tapeWord T (b::rest)) [])=
      cfg T (5+digit b) h 2 (tapeWord T (b::rest)) [] := by
  have he:=rawStep F T 5 h 1 (tapeWord T (b::rest)) [] (by decide) (tape_good _ _ _)
  have hb:(tapeWord T (b::rest)).getD 1 0=digit b:=by simpa using tape_read_append T [] rest b
  rw [hb] at he
  have hset:(tapeWord T (b::rest)).set 1 (digit b)=tapeWord T (b::rest):=by rw [←hb,set_same]
  cases b <;> simp [digit,bitNat] at hset
  all_goals simpa [action,digit,bitNat,hset,moveInput,moveHead,appendAction,Nat.min_eq_right hh] using he

theorem pendingRead (F : Bits) (T h : Nat) (pre rest : Bits) (b c : Bool) (hh:h≤F.length+1) :
    step .search (some (code spec)) F
      (cfg T (5+digit b) h (pre.length+2) (tapeWord T (pre++b::c::rest)) pre)=
      cfg T (5+digit c) h (pre.length+3) (tapeWord T (pre++b::c::rest)) (pre++[b]) := by
  have hb:5+digit b<8:=by cases b <;> decide
  have he:=rawStep F T (5+digit b) h (pre.length+2) (tapeWord T (pre++b::c::rest)) pre hb (tape_good _ _ _)
  have hc:(tapeWord T (pre++b::c::rest)).getD (pre.length+2) 0=digit c:=by
    have h:=tape_read_append T (pre++[b]) rest c
    simpa [List.append_assoc,Nat.add_assoc] using h
  rw [hc] at he
  have hs:(tapeWord T (pre++b::c::rest)).set (pre.length+2) (digit c)=tapeWord T (pre++b::c::rest):=by rw [←hc,set_same]
  cases b <;> cases c <;> simp [digit,bitNat] at hs
  all_goals simpa [action,digit,bitNat,hs,moveInput,moveHead,appendAction,Nat.min_eq_right hh] using he

theorem pendingEnd (F : Bits) (T h : Nat) (pre : Bits) (b : Bool) (hh:h≤F.length+1) :
    step .search (some (code spec)) F
      (cfg T (5+digit b) h (pre.length+2) (tapeWord T (pre++[b])) pre)=
      cfg T q h (pre.length+2) (tapeWord T (pre++[b])) (mark pre) := by
  have hb:5+digit b<8:=by cases b <;> decide
  have he:=rawStep F T (5+digit b) h (pre.length+2) (tapeWord T (pre++[b])) pre hb (tape_good _ _ _)
  have hc:(tapeWord T (pre++[b])).getD (pre.length+2) 0=0:=by
    rw [show pre.length+2=(pre++[b]).length+1 by simp]
    exact tape_end _ _ _ le_rfl
  rw [hc] at he
  have hs:(tapeWord T (pre++[b])).set (pre.length+2) 0=tapeWord T (pre++[b]):=by rw [←hc,set_same]
  cases b <;> simpa [action,digit,bitNat,hs,moveInput,moveHead,appendAction,mark,Nat.min_eq_right hh] using he

/-- Actual one-bit lookahead discards exactly the binary counter's high
one and then emits the output marker. All other appends are the authentic
preceding counter digit, never a reconstructed unavailable prefix. -/
theorem markedDrain (F : Bits) (T h : Nat) (pre rest : Bits) (b : Bool) (hh:h≤F.length+1) :
    let A:=tapeWord T (pre++b::(rest++[true]))
    run F (cfg T (5+digit b) h (pre.length+2) A pre) (rest.length+2)=
      cfg T q h (pre.length+rest.length+3) A (mark (pre++b::rest)) := by
  induction rest generalizing pre b with
  | nil=>
    dsimp only
    change run F _ (1+1)=_
    rw [run_add]
    have he:=pendingRead F T h pre [] b true hh
    have h0:run F (cfg T (5+digit b) h (pre.length+2) (tapeWord T (pre++b::[true])) pre) 1=
        cfg T (5+digit true) h ((pre++[b]).length+2) (tapeWord T ((pre++[b])++[true])) (pre++[b]):=by
      simpa [run,iter,List.append_assoc,Nat.add_assoc] using he
    simp only [List.nil_append]
    rw [h0]
    simpa [run,iter,List.append_assoc,Nat.add_assoc] using pendingEnd F T h (pre++[b]) true hh
  | cons c rest ih=>
    dsimp only
    rw [show (c::rest).length+2=1+(rest.length+2) by simp;omega,run_add]
    have h0:run F (cfg T (5+digit b) h (pre.length+2) (tapeWord T (pre++b::(c::rest++[true]))) pre) 1=
      cfg T (5+digit c) h ((pre++[b]).length+2) (tapeWord T ((pre++[b])++c::(rest++[true]))) (pre++[b]):=by
      simpa [run,iter,List.append_assoc,Nat.add_assoc] using pendingRead F T h pre (rest++[true]) b c hh
    rw [h0,ih (pre++[b]) c]
    simp [List.append_assoc,Nat.add_assoc,Nat.add_comm 1 rest.length]

theorem emitRun (F : Bits) (T h : Nat) (w : Bits) (hh:h≤F.length+1) :
    run F (cfg T 5 h 1 (tapeWord T (mark w)) []) (w.length+2)=
      cfg T q h (w.length+2) (tapeWord T (mark w)) (mark w) := by
  cases w with
  | nil=>
    change run F (cfg T 5 h 1 (tapeWord T [true]) []) (1+1)=_
    rw [run_add]
    have h0:run F (cfg T 5 h 1 (tapeWord T [true]) []) 1=
        cfg T (5+digit true) h 2 (tapeWord T [true]) []:=by simpa [run,iter] using readFirst F T h true [] hh
    rw [h0]
    simpa [run,iter,mark] using pendingEnd F T h [] true hh
  | cons b rest=>
    rw [show (b::rest).length+2=1+(rest.length+2) by simp;omega]
    change run F (cfg T 5 h 1 (tapeWord T (b::rest++[true])) []) (1+(rest.length+2))=_
    rw [run_add]
    have h0:run F (cfg T 5 h 1 (tapeWord T (b::rest++[true])) []) 1=
      cfg T (5+digit b) h 2 (tapeWord T (b::rest++[true])) []:=by
      simpa [run,iter] using readFirst F T h b (rest++[true]) hh
    rw [h0]
    simpa [mark,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using markedDrain F T h [] rest b hh

/-- Complete genuine native ordinary ordinal enumeration in degree
three, including arbitrary input bits (their length is the ordinal).
This is the actual candidate record generator needed by the literal
learner; it uses a binary counter, not unbounded enumeration. -/
theorem wordAt_rep : WRep (fun F=>wordAt F.length) := by
  refine ⟨PCMCounter.routine spec 2,fun F=>?_⟩
  let T:=(F.length+2)^3
  have hb:2≤F.length+2:=by omega
  have hT:2*(F.length+2)^2≤T:=by
    unfold T
    rw [Nat.pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ hb
  have hp:2*(F.length+2)≤(F.length+2)^2:=by rw [pow_two,Nat.mul_comm 2];exact Nat.mul_le_mul_left _ hb
  obtain ⟨t,ht,hr⟩:=countRun F T F.length (by omega) (by omega)
  let w:=wordAt F.length
  have hw:w.length≤F.length:=wordAt_length _
  let u:=2+(t+(1+(w.length+2)))
  have hu:u≤T:=by
    have h1:t≤F.length*(2*F.length+6):=ht
    have h2:u≤2*(F.length+2)^2:=by
      dsimp [u];nlinarith
    exact h2.trans hT
  have hRun:run F (initial .search (some (code spec)) T) u=
      cfg T q (F.length+1) (w.length+2) (tapeWord T (mark w)) (mark w):=by
    unfold u
    rw [run_add,startCounter F T (by omega),run_add,hr,run_add]
    have hE:run F (cfg T 2 (F.length+1) 0 (tapeWord T (mark w)) []) 1=
      cfg T 5 (F.length+1) 1 (tapeWord T (mark w)) []:=by simpa [run,iter] using enterEmit F T (mark w)
    rw [hE,emitRun F T (F.length+1) w (by omega)]
  rw [PCMCounter.initial_cfg] at hRun
  exact PCMCounter.routine_correct spec 2 F w u (F.length+1) (w.length+2) (tapeWord T (mark w)) hu hRun

#print axioms countRun
#print axioms markedDrain
#print axioms emitRun
#print axioms wordAt_rep
end ATG.PaperII.PCMOrdinalFull
