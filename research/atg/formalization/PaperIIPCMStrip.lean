import PaperIIPCMStreaming

/-! Actual strip-marker kernel on ALL raw words, including malformed.
It first scans to the right end while remembering last bit. If the
last bit is not true, it emits only the physical marker (logical []).
Otherwise rewinds to the left sentinel, then uses delayed one-bit
output so the final true marker is not reproduced. No earlier output
is emitted until the malformed-word test is resolved. -/
namespace ATG.PaperII.PCMStrip
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure PCMStreaming
open PCMCutoff (iter iter_add)
open PCMIdentity (cfg)

def action (s a : Nat) : Action :=
  if s<2 then
    if a=3 then if s=1 then ⟨2,0,0⟩ else ⟨6,1,2⟩
    else ⟨if a=2 then 1 else 0,2,0⟩
  else if s=2 then
    if a=0 then ⟨3,2,0⟩ else ⟨2,0,0⟩
  else if a=3 then ⟨6,1,2⟩
  else ⟨if a=2 then 5 else 4,2,if s=4 then 1 else if s=5 then 2 else 0⟩

def spec : PCMStreaming.Spec where
  q := 6
  action := action
  pos := by decide
  legal := by
    intro s a hs ha
    have hss : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 := by omega
    have haa : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
    rcases hss with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases haa with rfl|rfl|rfl|rfl <;> decide

def forwardState (F : Word) (i : Nat) : Nat :=
  if i=0 then 0 else if F.getD (i-1) false then 1 else 0

theorem forwardState_lt (F : Word) (i : Nat) : forwardState F i<2 := by
  unfold forwardState
  split
  · decide
  · split <;> decide

theorem start (F : Word) (T : Nat) :
    step .search (some (code spec)) F (cfg T 0 0 [])=cfg T 0 1 [] := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  simp [spec,action,inputSymbol,moveInput,moveHead,appendAction,cfg]

theorem bit (F : Word) (T i : Nat) (hi : i<F.length) :
    step .search (some (code spec)) F (cfg T (forwardState F i) (i+1) []) =
      cfg T (forwardState F (i+1)) (i+2) [] := by
  have hs := forwardState_lt F i
  have ha : inputSymbol F (i+1)=bitNat F[i]+1 := by
    simp [inputSymbol,show i+1≤F.length by omega,List.getD_eq_getElem?_getD,hi]
  rw [step_live _ _ _ _ _ _ (by change forwardState F i<6; omega),ha]
  simp only [spec,action,if_pos hs]
  cases hb : F[i] <;>
    simp [hb,bitNat,moveInput,moveHead,appendAction,cfg,forwardState,
      Nat.min_eq_right (show i+1≤F.length by omega),List.getD_eq_getElem?_getD,hi]

theorem forward (F : Word) (T i : Nat) (hi : i≤F.length) :
    iter (step .search (some (code spec)) F) (cfg T 0 0 []) (i+1) =
      cfg T (forwardState F i) (i+1) [] := by
  induction i with
  | zero => simpa [iter,forwardState] using start F T
  | succ i ih =>
    rw [iter,ih (by omega)]
    exact bit F T i (by omega)

theorem wall_good (F : Word) (T : Nat) :
    step .search (some (code spec)) F (cfg T 1 (F.length+1) []) =
      cfg T 2 F.length [] := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  simp [spec,action,inputSymbol,moveInput,moveHead,appendAction,cfg]

theorem wall_bad (F : Word) (T : Nat) :
    step .search (some (code spec)) F (cfg T 0 (F.length+1) []) =
      cfg T 6 (F.length+1) [true] := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  simp [spec,action,inputSymbol,moveInput,moveHead,appendAction,cfg]

theorem back_step (F : Word) (T h : Nat) (hh : 0<h) :
    step .search (some (code spec)) F (cfg T 2 h []) =
      cfg T 2 (moveInput F.length h 0) [] := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  have hne : inputSymbol F h ≠ 0 := by
    unfold inputSymbol
    rw [if_neg (by omega)]
    split
    · omega
    · decide
  simp [spec,action,hne,appendAction,cfg]

theorem rewind (F : Word) (T n : Nat) (hn : n≤F.length) :
    iter (step .search (some (code spec)) F) (cfg T 2 n []) n =
      cfg T 2 0 [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [PCMCutoff.iter_shift,back_step _ _ _ (by omega)]
    have hm : moveInput F.length (n+1) 0=n := by
      simp [moveInput,moveHead,Nat.min_eq_right (by omega : n≤F.length+1)]
    rw [hm]
    exact ih (by omega)

theorem start_second (F : Word) (T : Nat) :
    step .search (some (code spec)) F (cfg T 2 0 [])=cfg T 3 1 [] := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  simp [spec,action,inputSymbol,moveInput,moveHead,appendAction,cfg]

def pending (F : Word) (i : Nat) : Nat :=
  if i=0 then 3 else if F.getD (i-1) false then 5 else 4

theorem pending_bounds (F : Word) (i : Nat) : 3≤pending F i ∧ pending F i<6 := by
  unfold pending
  split
  · decide
  · split <;> decide

theorem second_step (F : Word) (T i : Nat) (hi : i<F.length) :
    step .search (some (code spec)) F (cfg T (pending F i) (i+1) (F.take (i-1))) =
      cfg T (pending F (i+1)) (i+2) (F.take i) := by
  have hs := pending_bounds F i
  have ha : inputSymbol F (i+1)=bitNat F[i]+1 := by
    simp [inputSymbol,show i+1≤F.length by omega,List.getD_eq_getElem?_getD,hi]
  rw [step_live _ _ _ _ _ _ (by exact hs.2),ha]
  have hnot : ¬pending F i<2 := by omega
  have hnot' : pending F i≠2 := by omega
  cases i with
  | zero =>
    cases hb : F[0] <;>
      simp [spec,action,pending,hb,bitNat,moveInput,moveHead,appendAction,cfg,
        List.getD_eq_getElem?_getD,hi] <;> omega
  | succ i =>
    have hprev : i<F.length := by omega
    cases hb : F[i+1] <;> cases hc : F[i] <;>
      simp [spec,action,pending,hb,hc,bitNat,moveInput,moveHead,appendAction,cfg,
        Nat.min_eq_right (show i+2≤F.length by omega),List.getD_eq_getElem?_getD,
        List.take_succ_eq_append_getElem,hprev,hi]

theorem second_scan (F : Word) (T i : Nat) (hi:i≤F.length) :
    iter (step .search (some (code spec)) F) (cfg T 3 1 []) i =
      cfg T (pending F i) (i+1) (F.take (i-1)) := by
  induction i with
  | zero => simp [iter,pending]
  | succ i ih =>
    rw [iter,ih (by omega)]
    exact second_step F T i (by omega)

theorem second_wall (F : Word) (T : Nat) :
    step .search (some (code spec)) F
      (cfg T (pending F F.length) (F.length+1) (F.take (F.length-1))) =
      cfg T 6 (F.length+1) (mark (F.take (F.length-1))) := by
  have hs := pending_bounds F F.length
  rw [step_live _ _ _ _ _ _ (by exact hs.2)]
  have hnot : ¬pending F F.length<2 := by omega
  have hnot' : pending F F.length≠2 := by omega
  simp [spec,action,hnot,hnot',inputSymbol,moveInput,moveHead,appendAction,cfg,mark]

theorem valid_forwardState (raw : Word) :
    forwardState (mark raw) (mark raw).length=1 := by
  simp [forwardState,mark,List.getD_eq_getElem?_getD]

theorem invalid_forwardState {F : Word} (h : unmark F=none) :
    forwardState F F.length=0 := by
  cases hF : F.reverse with
  | nil =>
    have he := congrArg List.reverse hF
    simp at he
    subst F
    rfl
  | cons b bs =>
    cases b with
    | false =>
      have he := congrArg List.reverse hF
      simp at he
      rw [he]
      simp [forwardState,List.getD_eq_getElem?_getD]
    | true => simp [unmark,hF] at h

theorem good_run (raw : Word) (T : Nat) :
    let F := mark raw
    iter (step .search (some (code spec)) F) (cfg T 0 0 []) (3*F.length+4) =
      cfg T 6 (F.length+1) (mark raw) := by
  intro F
  let f := step .search (some (code spec)) F
  have h1 := forward F T F.length (by omega)
  have hgood : forwardState F F.length=1 := valid_forwardState raw
  rw [hgood] at h1
  have h2 := wall_good F T
  have h3 := rewind F T F.length (by omega)
  have h4 := start_second F T
  have h5 := second_scan F T F.length (by omega)
  have h6 := second_wall F T
  have htake : F.take (F.length-1)=raw := by simp [F,mark]
  change iter f (cfg T 0 0 []) _ = _
  rw [show 3*F.length+4=(F.length+1)+1+F.length+1+F.length+1 by omega,
    iter_add,iter_add,iter_add,iter_add,iter_add,h1]
  rw [show iter f (cfg T 1 (F.length+1) []) 1 = cfg T 2 F.length [] from h2,
    h3,show iter f (cfg T 2 0 []) 1 = cfg T 3 1 [] from h4,h5]
  change step .search (some (code spec)) F (cfg T (pending F F.length) (F.length+1) (F.take (F.length-1))) = _
  rw [h6,htake]

theorem bad_run (F : Word) (T : Nat) (h : unmark F=none) :
    iter (step .search (some (code spec)) F) (cfg T 0 0 []) (F.length+2) =
      cfg T 6 (F.length+1) [true] := by
  rw [iter,forward _ _ _ (by omega),invalid_forwardState h,wall_bad]

theorem strip_rep : WRep strip := by
  refine ⟨routine spec 1,fun F => ?_⟩
  cases hu : unmark F with
  | none =>
    have hout : strip F=[] := by simp [strip,hu]
    rw [hout]
    apply routine_correct spec 1 F [] (F.length+2) (F.length+1)
    · rw [show 1+1=2 by decide,pow_two]
      exact Nat.le_mul_self _
    · exact bad_run F _ hu
  | some raw =>
    have hF := unmark_exact hu
    have hout : strip F=raw := by simp [strip,hu]
    rw [hout,hF]
    apply routine_correct spec 1 (mark raw) raw (3*(mark raw).length+4) ((mark raw).length+1)
    · rw [show 1+1=2 by decide,pow_two]
      simp only [Nat.add_mul,Nat.mul_add]
      omega
    · exact good_run raw _

#print axioms forward
#print axioms rewind
#print axioms second_scan
#print axioms good_run
#print axioms bad_run
#print axioms strip_rep
end ATG.PaperII.PCMStrip
