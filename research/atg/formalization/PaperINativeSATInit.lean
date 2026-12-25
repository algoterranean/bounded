import PaperINativeSATCarry

/-! Physical initialization: copy only the input length as false
assignment digits (not the input bits), retain blank origin/end, then
rewind both heads to the beginning of the first assignment trial. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace PaperI.NativeSATInit
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATTape PaperI.NativeSATCarry
open ATG.PaperII.PCMDecisionCounter
open ATG.PaperII.PCMRight (set_same)
open ATG.PaperII.PCMCutoff (iter iter_add)

theorem tape_set_extend (T : Nat) (a : Bits) (h:a.length<T) :
    (tapeWord T a).set (a.length+1) 1=tapeWord T (a++[false]) := by
  unfold tapeWord
  simp only [List.set_cons_succ,List.map_append,List.map_cons,List.map_nil,List.length_append,List.length_singleton]
  rw [List.set_append_right _ _ (by simp),List.length_map,Nat.sub_self]
  have he : T-a.length=(T-(a.length+1))+1 := by omega
  rw [he,List.replicate_succ,List.set_cons_zero,List.append_assoc]
  rfl

theorem data_symbol (F : Bits) (j : Nat) (h:j<F.length) :
    inputSymbol F (j+1)=1 ∨ inputSymbol F (j+1)=2 := by
  unfold inputSymbol
  simp [show ¬j+1=0 by omega,show j+1≤F.length by omega]
  cases F.getD j false <;> simp [bitNat]

theorem init_step (F : Bits) (T j : Nat) (h:j<F.length) (ht:j<T) :
    step .decision (some nativeCode) F
      (cfg T 1 (j+1) (j+1) (tapeWord T (List.replicate j false))) =
      cfg T 1 (j+2) (j+2) (tapeWord T (List.replicate (j+1) false)) := by
  have he := tick_raw F T 1 (j+1) (j+1) (tapeWord T (List.replicate j false)) (by decide) (tape_good _ _ _)
  have hz := tape_end T (List.replicate j false) j (by simp)
  have hen := tape_set_extend T (List.replicate j false) (by simpa using ht)
  simp only [List.length_replicate] at hen
  have hs : List.replicate (j+1) false=List.replicate j false++[false] := List.replicate_succ'
  rcases data_symbol F j h with hh|hh <;> rw [hh,hz] at he <;>
    simpa [actionRaw,moveInput,moveHead,Nat.min_eq_right (show j+2≤F.length+1 by omega),hen,hs,Nat.add_assoc] using he

theorem init_scan (F : Bits) (T j : Nat) (h:j≤F.length) (ht:j≤T) :
    iter (step .decision (some nativeCode) F) (cfg T 1 1 1 (tapeWord T [])) j =
      cfg T 1 (j+1) (j+1) (tapeWord T (List.replicate j false)) := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [iter_add,ih (by omega) (by omega)]
    simpa [iter,Nat.add_assoc] using init_step F T j (by omega) (by omega)

theorem start_scan (F : Bits) (T : Nat) :
    step .decision (some nativeCode) F (initial .decision (some nativeCode) T)=
      cfg T 1 1 1 (tapeWord T []) := by
  rw [start_config]
  have he:=tick_raw F T 0 0 0 (List.replicate (T+1) 0) (by decide)
    (by rw [List.replicate_succ];simp)
  rw [show List.replicate (T+1) 0=tapeWord T [] by simp [tapeWord,List.replicate_succ]] at he
  simpa [actionRaw,tape_origin,tapeWord,moveInput,moveHead,set_same] using he

theorem init_all (F : Bits) (T : Nat) (ht:F.length≤T) :
    ∃ t,iter (step .decision (some nativeCode) F) (initial .decision (some nativeCode) T) t=
      cfg T (base 0) 1 0 (tapeWord T (List.replicate F.length false)) := by
  let N:=F.length
  let a:=List.replicate N false
  let t:=1+N+1+(N+1)+(N+2)
  refine ⟨t,?_⟩
  have hs : iter (step .decision (some nativeCode) F) (initial .decision (some nativeCode) T) 1=
      cfg T 1 1 1 (tapeWord T []) := by simpa [iter] using start_scan F T
  have hscan:=init_scan F T N le_rfl ht
  have he:=tick_raw F T 1 (N+1) (N+1) (tapeWord T a) (by decide) (tape_good _ _ _)
  have hA : (tapeWord T a).getD (N+1) 0=0 := tape_end T a N (by simp [a])
  have hset : (tapeWord T a).set (N+1) 0=tapeWord T a := by rw [←hA,set_same]
  rw [show inputSymbol F (N+1)=3 from input_at_end F,hA] at he
  have hstep : iter (step .decision (some nativeCode) F) (cfg T 1 (N+1) (N+1) (tapeWord T a)) 1=
      cfg T 2 (N+1) N (tapeWord T a) := by
    simpa [iter,actionRaw,moveInput,moveHead,Nat.min_eq_right (show N+1≤F.length+1 by rfl),hset] using he
  have hre:=rewind_finish F T 2 (N+1) N a (Or.inl rfl) (by rfl) (by simp [a])
  have hir:=input_reset F T (N+1) a (by rfl)
  unfold t
  rw [show 1+N+1+(N+1)+(N+2)=1+(N+(1+((N+1)+(N+2)))) by omega,
    iter_add,hs,iter_add,hscan]
  change iter (step .decision (some nativeCode) F) (cfg T 1 (N+1) (N+1) (tapeWord T a))
    (1+(N+1+(N+2)))=_
  rw [iter_add,hstep,iter_add,hre]
  simpa using hir

#print axioms tape_set_extend
#print axioms data_symbol
#print axioms init_step
#print axioms init_scan
#print axioms start_scan
#print axioms init_all
end PaperI.NativeSATInit
