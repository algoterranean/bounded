import PaperIIPCMRight

/-! Actual native left projection of length-delimited raw pair. First
validate all advertised first-field bits with the original unary counter,
without emitting anything. Then rewind to the true left wall, reread
the unary header, and emit the validated field while popping marks.
Malformed words return logical empty, with no append-only leak. -/
namespace ATG.PaperII.PCMLeft
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure PCMCounter
open PCMCutoff (iter iter_add)
open PCMRight (tape tape_read tape_init tape_push tape_pop set_same set_same_option bit_at wall_at
  header_none header_prefix header_delimiter)

def action (s a w : Nat) : Action :=
  if s=0 then
    if a=0 then ⟨0,2,2,2,0⟩
    else if a=2 then ⟨0,2,1,2,0⟩
    else if a=1 then ⟨1,2,w,0,0⟩
    else ⟨5,1,w,1,2⟩
  else if s=1 then
    if w=2 then ⟨2,0,w,1,0⟩
    else if a=3 then ⟨5,1,w,1,2⟩
    else ⟨1,2,0,0,0⟩
  else if s=2 then
    if a=0 then ⟨3,2,w,2,0⟩
    else ⟨2,0,w,1,0⟩
  else if s=3 then
    if a=2 then ⟨3,2,1,2,0⟩
    else if a=1 then ⟨4,2,w,0,0⟩
    else ⟨5,1,w,1,2⟩
  else
    if w=2 then ⟨5,1,w,1,2⟩
    else if a=3 then ⟨5,1,w,1,2⟩
    else ⟨4,2,0,0,a⟩

def spec : PCMCounter.Spec where
  q := 5
  action := action
  pos := by decide
  legal := by
    intro s a w hs ha hw
    have hss : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 := by omega
    have haa : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
    have hww : w=0 ∨ w=1 ∨ w=2 := by omega
    rcases hss with rfl|rfl|rfl|rfl|rfl <;> rcases haa with rfl|rfl|rfl|rfl <;>
      rcases hww with rfl|rfl|rfl <;> decide

theorem start (F : Word) (T : Nat) :
    step .search (some (code spec)) F (cfg T 0 0 0 (List.replicate (T+1) 0) []) =
      cfg T 0 1 1 (tape T 0) [] := by
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by simp)]
  simp [spec,action,inputSymbol,moveInput,moveHead,appendAction,tape_init]

theorem push (F : Word) (T i : Nat) (hi:i<F.length) (hbit : F[i]=true) (hT:i<T) :
    step .search (some (code spec)) F (cfg T 0 (i+1) (i+1) (tape T i) []) =
      cfg T 0 (i+2) (i+2) (tape T (i+1)) [] := by
  have hw : (tape T i).getD (i+1) 0=0 := by
    rw [tape_read _ _ _ (by omega)]
    simp
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw,bit_at F i hi,hbit]
  simp [spec,action,bitNat,moveInput,moveHead,appendAction,tape_push T i hT,
    Nat.min_eq_right (show i+1≤F.length by omega)]

theorem delimiter (F : Word) (T i : Nat) (hi:i<F.length) (hbit : F[i]=false) (hT:i<T) :
    step .search (some (code spec)) F (cfg T 0 (i+1) (i+1) (tape T i) []) =
      cfg T 1 (i+2) i (tape T i) [] := by
  have hw : (tape T i).getD (i+1) 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),bit_at F i hi,hbit]
  simp [spec,action,bitNat,moveInput,moveHead,appendAction,
    Nat.min_eq_right (show i+1≤F.length by omega)]

theorem header_scan (F : Word) (T i : Nat) (hi:i≤F.length) (hT:i≤T)
    (h : ∀ j : Nat, j < i → F.getD j false=true) :
    iter (step .search (some (code spec)) F) (cfg T 0 0 0 (List.replicate (T+1) 0) []) (i+1) =
      cfg T 0 (i+1) (i+1) (tape T i) [] := by
  induction i with
  | zero => simpa [iter] using start F T
  | succ i ih =>
    rw [iter,ih (by omega) (by omega) (fun j hj => h j (by omega))]
    apply push F T i (by omega) _ (by omega)
    have hi' : i<F.length := by omega
    simpa [List.getD_eq_getElem?_getD,hi'] using h i (by omega)

theorem missing_delimiter (F : Word) (T : Nat) (hT:F.length<T) :
    step .search (some (code spec)) F
      (cfg T 0 (F.length+1) (F.length+1) (tape T F.length) []) =
      cfg T 5 (F.length+1) (F.length+1) (tape T F.length) [true] := by
  have hw : (tape T F.length).getD (F.length+1) 0=0 := by
    rw [tape_read _ _ _ (by omega)]
    simp
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),wall_at]
  simp [spec,action,moveInput,moveHead,appendAction]

theorem skip (F : Word) (T p n : Nat) (hp:p<F.length) (hn:0<n) (hT:n≤T) :
    step .search (some (code spec)) F (cfg T 1 (p+1) n (tape T n) [])=
      cfg T 1 (p+2) (n-1) (tape T (n-1)) [] := by
  have hw : (tape T n).getD n 0=1 := by
    rw [tape_read _ _ _ hT]
    simp [show n≠0 by omega]
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw,bit_at F p hp]
  cases hb : F[p] <;>
    simp [spec,action,bitNat,moveInput,moveHead,appendAction,tape_pop T n hn hT,
      Nat.min_eq_right (show p+1≤F.length by omega)]

theorem skip_run (F : Word) (T p n k : Nat) (hk:k≤n) (hp:p+k≤F.length) (hT:n≤T) :
    iter (step .search (some (code spec)) F) (cfg T 1 (p+1) n (tape T n) []) k =
      cfg T 1 (p+k+1) (n-k) (tape T (n-k)) [] := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter,ih (by omega) (by omega)]
    have h := skip F T (p+k) (n-k) (by omega) (by omega) (by omega)
    exact h

theorem truncated (F : Word) (T n : Nat) (hn:0<n) (hT:n≤T) :
    step .search (some (code spec)) F (cfg T 1 (F.length+1) n (tape T n) []) =
      cfg T 5 (F.length+1) n (tape T n) [true] := by
  have hw : (tape T n).getD n 0=1 := by rw [tape_read _ _ _ hT]; simp [show n≠0 by omega]
  have hset : (tape T n).set n 1=tape T n := by rw [←hw,set_same]
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw,wall_at]
  simp [spec,action,moveInput,moveHead,appendAction,hset]

theorem truncated_run (n : Nat) (tail : Word) (T : Nat) (hn:tail.length<n)
    (hT : (List.replicate n true ++ false::tail).length<T) :
    let F := List.replicate n true ++ false::tail
    iter (step .search (some (code spec)) F) (cfg T 0 0 0 (List.replicate (T+1) 0) []) (F.length+2) =
      cfg T 5 (F.length+1) (n-tail.length) (tape T (n-tail.length)) [true] := by
  intro F
  change F.length<T at hT
  let f := step .search (some (code spec)) F
  have hlen : F.length=n+1+tail.length := by simp [F]; omega
  have hpre := header_scan F T n (by omega) (by omega) (header_prefix n tail)
  have hd := delimiter F T n (by omega) (header_delimiter n tail) (by omega)
  have hs := skip_run F T (n+1) n tail.length (by omega) (by omega) (by omega)
  have hskip : iter f (cfg T 1 (n+2) n (tape T n) []) tail.length =
      cfg T 1 (F.length+1) (n-tail.length) (tape T (n-tail.length)) [] := by simpa [f,hlen] using hs
  have hend := truncated F T (n-tail.length) (by omega) (by omega)
  change iter f _ _ = _
  rw [show F.length+2=(n+1)+1+tail.length+1 by omega,iter_add,iter_add,iter_add,hpre,
    show iter f (cfg T 0 (n+1) (n+1) (tape T n) []) 1=cfg T 1 (n+2) n (tape T n) [] from hd,hskip]
  exact hend

theorem missing_run (F : Word) (T : Nat) (h : RawParser.readUnaryHeader F=none) (hT:F.length<T) :
    iter (step .search (some (code spec)) F) (cfg T 0 0 0 (List.replicate (T+1) 0) []) (F.length+2) =
      cfg T 5 (F.length+1) (F.length+1) (tape T F.length) [true] := by
  rw [iter,header_scan F T F.length (by omega) (by omega) (header_none F h),missing_delimiter _ _ hT]


theorem start_rewind (F : Word) (T p : Nat) (hp:p≤F.length) :
    step .search (some (code spec)) F (cfg T 1 (p+1) 0 (tape T 0) []) =
      cfg T 2 p 0 (tape T 0) [] := by
  have hw : (tape T 0).getD 0 0=2 := by rw [tape_read _ _ _ (by omega)]; simp
  have hset : (tape T 0).set 0 2=tape T 0 := by rw [←hw,set_same]
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw]
  simp [spec,action,moveInput,moveHead,appendAction,Nat.min_eq_right (show p≤F.length+1 by omega),hset]

theorem rewind_step (F : Word) (T h : Nat) (hh : 0<h) (hF : h≤F.length) :
    step .search (some (code spec)) F (cfg T 2 h 0 (tape T 0) []) =
      cfg T 2 (h-1) 0 (tape T 0) [] := by
  have hw : (tape T 0).getD 0 0=2 := by rw [tape_read _ _ _ (by omega)]; simp
  have hset : (tape T 0).set 0 2=tape T 0 := by rw [←hw,set_same]
  have hne : inputSymbol F h≠0 := by
    unfold inputSymbol
    rw [if_neg (by omega),if_pos hF]
    omega
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw]
  simp [spec,action,hne,moveInput,moveHead,appendAction,Nat.min_eq_right (show h-1≤F.length+1 by omega),hset]

theorem rewind_run (F : Word) (T h : Nat) (hF : h≤F.length) :
    iter (step .search (some (code spec)) F) (cfg T 2 h 0 (tape T 0) []) h =
      cfg T 2 0 0 (tape T 0) [] := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [PCMCutoff.iter_shift,rewind_step _ _ _ (by omega) (by omega)]
    exact ih (by omega)

theorem restart (F : Word) (T : Nat) :
    step .search (some (code spec)) F (cfg T 2 0 0 (tape T 0) []) =
      cfg T 3 1 1 (tape T 0) [] := by
  have hw : (tape T 0).getD 0 0=2 := by rw [tape_read _ _ _ (by omega)]; simp
  have hset : (tape T 0).set 0 2=tape T 0 := by rw [←hw,set_same]
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw]
  simp [spec,action,inputSymbol,moveInput,moveHead,appendAction,hset]

theorem push_second (F : Word) (T i : Nat) (hi:i<F.length) (hbit : F[i]=true) (hT:i<T) :
    step .search (some (code spec)) F (cfg T 3 (i+1) (i+1) (tape T i) []) =
      cfg T 3 (i+2) (i+2) (tape T (i+1)) [] := by
  have hw : (tape T i).getD (i+1) 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw,bit_at F i hi,hbit]
  simp [spec,action,bitNat,moveInput,moveHead,appendAction,tape_push T i hT,
    Nat.min_eq_right (show i+1≤F.length by omega)]

theorem header_second (F : Word) (T i : Nat) (hi:i≤F.length) (hT:i≤T)
    (h : ∀ j : Nat, j < i → F.getD j false=true) :
    iter (step .search (some (code spec)) F) (cfg T 3 1 1 (tape T 0) []) i =
      cfg T 3 (i+1) (i+1) (tape T i) [] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [iter,ih (by omega) (by omega) (fun j hj => h j (by omega))]
    apply push_second F T i (by omega) _ (by omega)
    have hi' : i<F.length := by omega
    simpa [List.getD_eq_getElem?_getD,hi'] using h i (by omega)

theorem delimiter_second (F : Word) (T i : Nat) (hi:i<F.length) (hbit : F[i]=false) (hT:i<T) :
    step .search (some (code spec)) F (cfg T 3 (i+1) (i+1) (tape T i) []) =
      cfg T 4 (i+2) i (tape T i) [] := by
  have hw : (tape T i).getD (i+1) 0=0 := by rw [tape_read _ _ _ (by omega)]; simp
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),bit_at F i hi,hbit]
  simp [spec,action,bitNat,moveInput,moveHead,appendAction,Nat.min_eq_right (show i+1≤F.length by omega)]

theorem output_bit (F : Word) (T p n k : Nat)
    (hp:p+k<F.length) (hn:k<n) (hT:n≤T) :
    step .search (some (code spec)) F
      (cfg T 4 (p+k+1) (n-k) (tape T (n-k)) ((F.drop p).take k)) =
      cfg T 4 (p+k+2) (n-(k+1)) (tape T (n-(k+1))) ((F.drop p).take (k+1)) := by
  have hpos : 0<n-k := by omega
  have hw : (tape T (n-k)).getD (n-k) 0=1 := by
    rw [tape_read _ _ _ (by omega)]
    simp [show n-k≠0 by omega]
  have hpop : (tape T (n-k)).set (n-k) 0=tape T (n-(k+1)) := by
    rw [tape_pop _ _ hpos (by omega),show n-k-1=n-(k+1) by omega]
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw,bit_at F (p+k) hp]
  have hk : k<(F.drop p).length := by simp; omega
  have he : (F.drop p)[k]=F[p+k] := by simp [List.getElem_drop]
  rw [List.take_succ_eq_append_getElem hk,he]
  cases hb : F[p+k] <;>
    simp [spec,action,bitNat,moveInput,moveHead,appendAction,hpop,
      Nat.min_eq_right (show p+k+1≤F.length by omega),show n-k-1=n-(k+1) by omega]

theorem output_run (F : Word) (T p n k : Nat) (hk:k≤n) (hp:p+k≤F.length) (hT:n≤T) :
    iter (step .search (some (code spec)) F) (cfg T 4 (p+1) n (tape T n) []) k =
      cfg T 4 (p+k+1) (n-k) (tape T (n-k)) ((F.drop p).take k) := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter,ih (by omega) (by omega)]
    exact output_bit F T p n k (by omega) (by omega) hT

theorem output_end (F : Word) (T p : Nat) (out : Word) (hp:p≤F.length) :
    step .search (some (code spec)) F (cfg T 4 (p+1) 0 (tape T 0) out) =
      cfg T 5 (p+1) 0 (tape T 0) (mark out) := by
  have hw : (tape T 0).getD 0 0=2 := by rw [tape_read _ _ _ (by omega)]; simp
  have hset : (tape T 0).set 0 2=tape T 0 := by rw [←hw,set_same]
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw]
  simp [spec,action,moveInput,moveHead,appendAction,Nat.min_eq_right hp,hset,mark]

theorem good_run (n : Nat) (tail : Word) (T : Nat) (hn:n≤tail.length)
    (hT : (List.replicate n true ++ false::tail).length<T) :
    let F := List.replicate n true ++ false::tail
    iter (step .search (some (code spec)) F) (cfg T 0 0 0 (List.replicate (T+1) 0) []) (6*n+7) =
      cfg T 5 (2*n+2) 0 (tape T 0) (mark (tail.take n)) := by
  intro F
  change F.length<T at hT
  let f := step .search (some (code spec)) F
  have hlen : F.length=n+1+tail.length := by simp [F]; omega
  have hp : 2*n+1≤F.length := by omega
  have hpre := header_scan F T n (by omega) (by omega) (header_prefix n tail)
  have hd := delimiter F T n (by omega) (header_delimiter n tail) (by omega)
  have hs := skip_run F T (n+1) n n (by omega) (by omega) (by omega)
  have hskip : iter f (cfg T 1 (n+2) n (tape T n) []) n =
      cfg T 1 (2*n+2) 0 (tape T 0) [] := by
    simpa [f,show n+1+n+1=2*n+2 by omega] using hs
  have hr : step .search (some (code spec)) F (cfg T 1 (2*n+2) 0 (tape T 0) []) =
      cfg T 2 (2*n+1) 0 (tape T 0) [] := start_rewind F T (2*n+1) hp
  have hrew := rewind_run F T (2*n+1) hp
  have hrestart := restart F T
  have hpre2 := header_second F T n (by omega) (by omega) (header_prefix n tail)
  have hd2 := delimiter_second F T n (by omega) (header_delimiter n tail) (by omega)
  have hout := output_run F T (n+1) n n (by omega) (by omega) (by omega)
  have htake : ((F.drop (n+1)).take n)=tail.take n := by
    simp [F,List.drop_append,show n+1-n=1 by omega,show n-(n+1)=0 by omega]
  have hout' : iter f (cfg T 4 (n+2) n (tape T n) []) n =
      cfg T 4 (2*n+2) 0 (tape T 0) (tail.take n) := by
    simpa [f,show n+1+n+1=2*n+2 by omega,htake] using hout
  have hend : step .search (some (code spec)) F (cfg T 4 (2*n+2) 0 (tape T 0) (tail.take n)) =
      cfg T 5 (2*n+2) 0 (tape T 0) (mark (tail.take n)) :=
    output_end F T (2*n+1) (tail.take n) hp
  have hvalid : iter f (cfg T 0 0 0 (List.replicate (T+1) 0) []) (2*n+2) =
      cfg T 1 (2*n+2) 0 (tape T 0) [] := by
    rw [show 2*n+2=(n+1)+1+n by omega,iter_add,iter_add,hpre]
    rw [show iter f (cfg T 0 (n+1) (n+1) (tape T n) []) 1=
      cfg T 1 (n+2) n (tape T n) [] from hd,hskip]
    congr 1; omega
  have hback : iter f (cfg T 1 (2*n+2) 0 (tape T 0) []) (2*n+3) =
      cfg T 3 1 1 (tape T 0) [] := by
    rw [show 2*n+3=1+(2*n+1)+1 by omega,iter_add,iter_add]
    rw [show iter f (cfg T 1 (2*n+2) 0 (tape T 0) []) 1=
      cfg T 2 (2*n+1) 0 (tape T 0) [] from hr,hrew]
    exact hrestart
  have hread : iter f (cfg T 3 1 1 (tape T 0) []) (2*n+2) =
      cfg T 5 (2*n+2) 0 (tape T 0) (mark (tail.take n)) := by
    rw [show 2*n+2=n+1+n+1 by omega,iter_add,iter_add,iter_add,hpre2]
    rw [show iter f (cfg T 3 (n+1) (n+1) (tape T n) []) 1=
      cfg T 4 (n+2) n (tape T n) [] from hd2,hout']
    have he : n+1+n+1=2*n+2 := by omega
    rw [he]
    exact hend
  change iter f _ _ = _
  calc
    _ = iter f (cfg T 0 0 0 (List.replicate (T+1) 0) []) ((2*n+2)+(2*n+3)+(2*n+2)) := by congr 1; omega
    _ = _ := by
      rw [iter_add f _ ((2*n+2)+(2*n+3)) (2*n+2),iter_add f _ (2*n+2) (2*n+3),hvalid,hback,hread]

theorem left_semantics (F : Word) :
    left F = match RawParser.readUnaryHeader F with
      | none => []
      | some (n,tail) => if n≤tail.length then tail.take n else [] := by
  unfold left RawParser.readPair
  have hs : RawParser.stripMarker (mark F)=some F := (RawParser.stripMarker_iff _ _).mpr rfl
  rw [hs]
  cases h : RawParser.readUnaryHeader F with
  | none => simp [h]
  | some p => obtain ⟨n,tail⟩ := p; simp [h]; split <;> rfl

theorem left_rep : WRep left := by
  refine ⟨routine spec 1,fun F => ?_⟩
  rw [left_semantics]
  let T := (F.length+2)^2
  have hT : F.length<T := by dsimp [T]; rw [pow_two]; simp only [Nat.add_mul,Nat.mul_add]; omega
  cases hh : RawParser.readUnaryHeader F with
  | none =>
    apply routine_correct spec 1 F [] (F.length+2) (F.length+1) (F.length+1) (tape T F.length)
    · rw [show 1+1=2 by decide,pow_two]; exact Nat.le_mul_self _
    · exact missing_run F T hh hT
  | some p =>
    obtain ⟨n,tail⟩ := p
    have hF : F=List.replicate n true ++ false::tail := by
      simpa [List.append_assoc] using (RawParser.readUnaryHeader_iff _ _ _).mp hh
    have hT' : (List.replicate n true ++ false::tail).length<T := by rw [←hF]; exact hT
    by_cases hn : n≤tail.length
    · simp only [if_pos hn]
      change searchValue (routine spec 1) (mark F)=mark (tail.take n)
      apply routine_correct spec 1 F (tail.take n) (6*n+7) (2*n+2) 0 (tape T 0)
      · have hlen : F.length=n+1+tail.length := by rw [hF]; simp; omega
        rw [show 1+1=2 by decide,pow_two]
        simp only [Nat.add_mul,Nat.mul_add]
        omega
      · have hr := good_run n tail T hn hT'
        dsimp only at hr
        rw [←hF] at hr
        exact hr
    · simp only [if_neg hn]
      change searchValue (routine spec 1) (mark F)=mark []
      apply routine_correct spec 1 F [] (F.length+2) (F.length+1) (n-tail.length) (tape T (n-tail.length))
      · rw [show 1+1=2 by decide,pow_two]; exact Nat.le_mul_self _
      · have hr := truncated_run n tail T (by omega) hT'
        dsimp only at hr
        rw [←hF] at hr
        exact hr

#print axioms header_scan
#print axioms skip_run
#print axioms rewind_run
#print axioms output_run
#print axioms good_run
#print axioms truncated_run
#print axioms missing_run
#print axioms left_rep
end ATG.PaperII.PCMLeft
