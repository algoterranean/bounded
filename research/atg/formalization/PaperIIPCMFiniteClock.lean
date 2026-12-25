import PaperIIPCMDecisionCounter

/-! Clock-preserving native compiler for fixed two-way finite-control
Boolean source tables at the exact degree-one clock. The timer is a
physical unary tape; a larger wrapper horizon is never substituted
for the original source cutoff. This is a restricted compiler fragment,
not generic native closure. -/
namespace ATG.PaperII.PCMFiniteClock
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure PCMDecisionCounter
open PCMCutoff (iter iter_add iter_shift)
open PCMRight (tape tape_read tape_init tape_push set_same)

structure Source where
  q : Nat
  delta : Nat → Nat → Nat × Nat
  pos : 0<q
  legal : ∀ s a, s<q → a<4 → (delta s a).1≤q+1 ∧ (delta s a).2<3

def sourceSpec (S : Source) : PCMDecisionCounter.Spec where
  q := S.q
  action s a _ := ⟨(S.delta s a).1,(S.delta s a).2,0,1⟩
  pos := S.pos
  legal := by
    intro s a w hs ha hw
    obtain ⟨h1,h2⟩ := S.legal s a hs ha
    exact ⟨h1,h2,by simp,by simp⟩

def semanticStep (S : Source) (F : Word) (z : Nat × Nat) : Nat × Nat :=
  if z.1<S.q then
    let r:=S.delta z.1 (inputSymbol F z.2)
    (r.1,moveInput F.length z.2 r.2)
  else z

def run (S : Source) (F : Word) : Nat → Nat × Nat
  | 0 => (0,0)
  | t+1 => semanticStep S F (run S F t)

theorem run_bound (S : Source) (F : Word) (t : Nat) :
    (run S F t).1≤S.q+1 ∧ (run S F t).2≤F.length+1 := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run,semanticStep]
    split
    · rename_i h
      exact ⟨(S.legal _ _ h (inputSymbol_bound _ _)).1,moveInput_bound _ _ _⟩
    · exact ih

theorem source_run (S : Source) (F : Word) (T t : Nat) :
    iter (step .decision (some (code (sourceSpec S))) F)
      (cfg T 0 0 0 (List.replicate (T+1) 0)) t =
      cfg T (run S F t).1 (run S F t).2 0 (List.replicate (T+1) 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iter,ih,run,semanticStep]
    split
    · rename_i h
      rw [step_live _ _ _ _ _ _ _ h (by simp)]
      simp [sourceSpec,moveHead]
    · rename_i h
      unfold step
      simp [cfg,code,sourceSpec,h]

theorem source_value (S : Source) (F : Word) :
    decisionValue (routine (sourceSpec S) 0) (mark F) =
      ((run S F (F.length+2)).1==S.q) := by
  let T:=F.length+2
  have hp := ATG.PaperII.Loader.serialize_exact .decision (code (sourceSpec S))
    (code_legal (sourceSpec S))
  have h := source_run S F T T
  rw [PCMCutoff.iter_chain] at h
  unfold decisionValue actualLast
  simp only [routine,Routine.degree,List.length_replicate,Nat.zero_add,Nat.pow_one,
    hp,unmark_mark,Bind.bind,Option.bind,initial_cfg]
  rw [show List.length F+2=T from rfl,h]
  rfl

def action (S : Source) (s a w : Nat) : Action :=
  if s=0 then ⟨1,1,2,2⟩
  else if s=1 then
    if a=3 then ⟨2,0,1,1⟩
    else ⟨1,2,1,2⟩
  else if s=2 then
    if a=0 then ⟨3,1,w,1⟩ else ⟨2,0,w,1⟩
  else
    let z := s-3
    if w=2 then ⟨if z=S.q then S.q+5 else S.q+6,1,w,1⟩
    else if z<S.q then ⟨(S.delta z a).1+3,(S.delta z a).2,w,0⟩
    else ⟨s,1,w,0⟩

def wrapper (S : Source) : PCMDecisionCounter.Spec where
  q := S.q+5
  action := action S
  pos := by omega
  legal := by
    intro s a w hs ha hw
    unfold action
    split
    · simp
    · split
      · split <;> simp
      · split
        · split <;> simp [hw]
        · dsimp
          split
          · split <;> simp [hw]
          · split
            · rename_i h
              obtain ⟨hd,hm⟩ := S.legal (s-3) a h ha
              simp [hw,hm]
              omega
            · simp [hw]
              omega

-- Timer tape remains intact while the native head moves left.
theorem input_nonwall {F : Word} {h : Nat} (hh:h≤F.length) : inputSymbol F h≠3 := by
  unfold inputSymbol
  by_cases h0 : h=0
  · simp [h0]
  · rw [if_neg h0,if_pos hh]
    cases F.getD (h-1) false <;> decide

theorem input_nonleft {F : Word} {h : Nat} (hh:0<h) : inputSymbol F h≠0 := by
  unfold inputSymbol
  rw [if_neg (by omega)]
  split
  · cases F.getD (h-1) false <;> decide
  · decide

theorem start (S : Source) (F : Word) (T : Nat) :
    step .decision (some (code (wrapper S))) F
      (cfg T 0 0 0 (List.replicate (T+1) 0)) =
      cfg T 1 0 1 (tape T 0) := by
  rw [step_live _ _ _ _ _ _ _ (by simp [wrapper]) (by simp)]
  simp [wrapper,action,moveInput,moveHead,tape_init]

theorem scanStep (S : Source) (F : Word) (T i : Nat) (hi:i≤F.length) (hT:i<T) :
    step .decision (some (code (wrapper S))) F
      (cfg T 1 i (i+1) (tape T i))=
      cfg T 1 (i+1) (i+2) (tape T (i+1)) := by
  have hw : (tape T i).getD (i+1) 0=0 := by
    rw [tape_read _ _ _ (by omega)]
    simp
  rw [step_live _ _ _ _ _ _ _ (by simp [wrapper]) (by rw [hw]; decide),hw]
  simp [wrapper,action,input_nonwall hi,moveInput,moveHead,PCMRight.tape_push T i hT,
    Nat.min_eq_right hi]

theorem scanRun (S : Source) (F : Word) (T i : Nat) (hi:i≤F.length+1) (hT:i≤T) :
    iter (step .decision (some (code (wrapper S))) F)
      (cfg T 0 0 0 (List.replicate (T+1) 0)) (i+1)=
      cfg T 1 i (i+1) (tape T i) := by
  induction i with
  | zero => exact start S F T
  | succ i ih =>
    rw [iter,ih (by omega) (by omega)]
    exact scanStep _ _ _ _ (by omega) (by omega)

theorem finishScan (S : Source) (F : Word) (T : Nat) (hT:F.length+2≤T) :
    step .decision (some (code (wrapper S))) F
      (cfg T 1 (F.length+1) (F.length+2) (tape T (F.length+1)))=
      cfg T 2 F.length (F.length+2) (tape T (F.length+2)) := by
  have hw : (tape T (F.length+1)).getD (F.length+2) 0=0 := by
    rw [tape_read _ _ _ hT]; simp
  rw [step_live _ _ _ _ _ _ _ (by simp [wrapper]) (by rw [hw]; decide),hw,PCMRight.wall_at]
  simp [wrapper,action,moveInput,moveHead,PCMRight.tape_push T (F.length+1) (by omega)]

theorem rewindStep (S : Source) (F : Word) (T h : Nat) (hh:0<h) (hF:h≤F.length)
    (hT:F.length+2≤T) :
    step .decision (some (code (wrapper S))) F
      (cfg T 2 h (F.length+2) (tape T (F.length+2)))=
      cfg T 2 (h-1) (F.length+2) (tape T (F.length+2)) := by
  have hw : (tape T (F.length+2)).getD (F.length+2) 0=1 := by
    rw [tape_read _ _ _ hT]; simp
  rw [step_live _ _ _ _ _ _ _ (by simp [wrapper]) (by rw [hw]; decide)]
  simp [wrapper,action,input_nonleft hh,moveInput,moveHead,
    Nat.min_eq_right (show h-1≤F.length+1 by omega)]

theorem rewindRun (S : Source) (F : Word) (T h : Nat) (hF:h≤F.length) (hT:F.length+2≤T) :
    iter (step .decision (some (code (wrapper S))) F)
       (cfg T 2 h (F.length+2) (tape T (F.length+2))) h=
       cfg T 2 0 (F.length+2) (tape T (F.length+2)) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [iter_shift,rewindStep _ _ _ _ (by omega) (by omega) hT]
    exact ih (by omega)

theorem enter (S : Source) (F : Word) (T : Nat) (hT:F.length+2≤T) :
    step .decision (some (code (wrapper S))) F
      (cfg T 2 0 (F.length+2) (tape T (F.length+2)))=
      cfg T 3 0 (F.length+2) (tape T (F.length+2)) := by
  have hw : (tape T (F.length+2)).getD (F.length+2) 0=1 := by
    rw [tape_read _ _ _ hT]; simp
  rw [step_live _ _ _ _ _ _ _ (by simp [wrapper]) (by rw [hw]; decide)]
  simp [wrapper,action,inputSymbol,moveInput,moveHead]

theorem tick (S : Source) (F : Word) (T t : Nat)
    (ht:t<F.length+2) (hT:F.length+2≤T) :
    step .decision (some (code (wrapper S))) F
      (cfg T ((run S F t).1+3) (run S F t).2 (F.length+2-t) (tape T (F.length+2))) =
      cfg T ((run S F (t+1)).1+3) (run S F (t+1)).2 (F.length+2-(t+1))
        (tape T (F.length+2)) := by
  obtain ⟨hs,hh⟩ := run_bound S F t
  have hw : (tape T (F.length+2)).getD (F.length+2-t) 0=1 := by
    rw [tape_read _ _ _ (by omega)]
    simp [show F.length+2-t≠0 by omega]
  have hset : (tape T (F.length+2)).set (F.length+2-t) 1=tape T (F.length+2) := by
    rw [←hw,set_same]
  rw [step_live _ _ _ _ _ _ _ (by simp [wrapper]; omega) (by rw [hw]; decide),hw]
  rw [run,semanticStep]
  by_cases h : (run S F t).1<S.q
  · simp [wrapper,action,h,show (run S F t).1+3≠1 by omega,
      show (run S F t).1+3≠2 by omega,hset,moveHead,Nat.sub_sub]
  · simp [wrapper,action,h,show (run S F t).1+3≠1 by omega,
      show (run S F t).1+3≠2 by omega,hset,moveHead,Nat.sub_sub,moveInput,Nat.min_eq_right hh]

theorem ticks (S : Source) (F : Word) (T t : Nat)
    (ht:t≤F.length+2) (hT:F.length+2≤T) :
    iter (step .decision (some (code (wrapper S))) F)
      (cfg T 3 0 (F.length+2) (tape T (F.length+2))) t =
      cfg T ((run S F t).1+3) (run S F t).2 (F.length+2-t)
        (tape T (F.length+2)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iter,ih (by omega),tick S F T t (by omega) hT]

theorem verdict (S : Source) (F : Word) (T : Nat) (_hT:F.length+2≤T) :
    let z := run S F (F.length+2)
    step .decision (some (code (wrapper S))) F
      (cfg T (z.1+3) z.2 0 (tape T (F.length+2))) =
      cfg T (if z.1==S.q then (wrapper S).q else (wrapper S).q+1) z.2 0
        (tape T (F.length+2)) := by
  intro z
  obtain ⟨hs,hh⟩ := run_bound S F (F.length+2)
  change z.1≤S.q+1 at hs
  change z.2≤F.length+1 at hh
  have hw : (tape T (F.length+2)).getD 0 0=2 := by rw [tape_read _ _ _ (by omega)]; simp
  have hset : (tape T (F.length+2)).set 0 2=tape T (F.length+2) :=
    (congrArg (fun x => (tape T (F.length+2)).set 0 x) hw.symm).trans (set_same _ _)
  rw [step_live _ _ _ _ _ _ _ (by simp [wrapper]; omega) (by rw [hw]; decide),hw]
  simp [wrapper,action,show z.1+3≠1 by omega,show z.1+3≠2 by omega,
    hset,moveInput,moveHead,Nat.min_eq_right hh]

theorem wrapperRun (S : Source) (F : Word) (T : Nat) (hT:F.length+2≤T) :
    let z := run S F (F.length+2)
    iter (step .decision (some (code (wrapper S))) F)
      (cfg T 0 0 0 (List.replicate (T+1) 0)) (3*F.length+7) =
      cfg T (if z.1==S.q then (wrapper S).q else (wrapper S).q+1) z.2 0
        (tape T (F.length+2)) := by
  intro z
  let f := step .decision (some (code (wrapper S))) F
  change iter f _ _ = _
  have hsc := scanRun S F T (F.length+1) (by omega) (by omega)
  have hf := finishScan S F T hT
  have hr := rewindRun S F T F.length (by omega) hT
  have he := enter S F T hT
  have ht := ticks S F T (F.length+2) (by omega) hT
  have hv := verdict S F T hT
  let c0 := cfg T 0 0 0 (List.replicate (T+1) 0)
  have ha : iter f c0 (F.length+2+1)=cfg T 2 F.length (F.length+2) (tape T (F.length+2)) := by
    rw [iter_add f c0 (F.length+2) 1]
    change f (iter f c0 (F.length+2)) = _
    rw [show iter f c0 (F.length+2)=cfg T 1 (F.length+1) (F.length+2) (tape T (F.length+1)) from hsc]
    exact hf
  have hb : iter f c0 ((F.length+2+1)+F.length)=cfg T 2 0 (F.length+2) (tape T (F.length+2)) := by
    rw [iter_add f c0 (F.length+2+1) F.length,ha]
    exact hr
  have hc : iter f c0 (((F.length+2+1)+F.length)+1)=cfg T 3 0 (F.length+2) (tape T (F.length+2)) := by
    rw [iter_add f c0 ((F.length+2+1)+F.length) 1]
    change f (iter f c0 ((F.length+2+1)+F.length)) = _
    rw [hb]
    exact he
  have hd : iter f c0 ((((F.length+2+1)+F.length)+1)+(F.length+2))=
      cfg T (z.1+3) z.2 0 (tape T (F.length+2)) := by
    rw [iter_add f c0 (((F.length+2+1)+F.length)+1) (F.length+2),hc]
    simpa [z] using ht
  change iter f c0 _ = _
  rw [show 3*F.length+7=((((F.length+2+1)+F.length)+1)+(F.length+2))+1 by omega,iter,hd]
  exact hv

theorem clock_preserving (S : Source) (F : Word) :
    decisionValue (routine (wrapper S) 2) (mark F) =
      decisionValue (routine (sourceSpec S) 0) (mark F) := by
  rw [source_value]
  let T := (F.length+2)^3
  have hTc : 4*(F.length+2)≤T := by
    calc
      _ ≤ (F.length+2)^2*(F.length+2) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show 2≤F.length+2 by omega) 2)
      _ = T := by rfl
  have hT : F.length+2≤T := by omega
  have hbound : 3*F.length+7≤T := by omega
  exact routine_correct (wrapper S) 2 F (3*F.length+7)
    (run S F (F.length+2)).2 0 (tape T (F.length+2))
    ((run S F (F.length+2)).1==S.q) hbound (wrapperRun S F T hT)

#print axioms source_value
#print axioms scanRun
#print axioms finishScan
#print axioms rewindRun
#print axioms enter
#print axioms ticks
#print axioms wrapperRun
#print axioms clock_preserving
end ATG.PaperII.PCMFiniteClock
