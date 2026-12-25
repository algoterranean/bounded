import PaperIIPCMCounter

/-! Native right projection for the actual length-delimited pair
1^|a|0 a b. A unary counter on the first physical work tape validates
whether the complete first field exists BEFORE emitting any output.
Malformed/no-delimiter/truncated inputs produce logical empty word.
-/
namespace ATG.PaperII.PCMRight
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure PCMCounter
open PCMCutoff (iter iter_add)

def action (s a w : Nat) : Action :=
  if s=0 then
    if a=0 then ⟨0,2,2,2,0⟩
    else if a=2 then ⟨0,2,1,2,0⟩
    else if a=1 then ⟨1,2,w,0,0⟩
    else ⟨3,1,w,1,2⟩
  else if s=1 then
    if w=2 then ⟨2,1,w,1,0⟩
    else if a=3 then ⟨3,1,w,1,2⟩
    else ⟨1,2,0,0,0⟩
  else
    if a=3 then ⟨3,1,w,1,2⟩
    else ⟨2,2,w,1,a⟩

def spec : PCMCounter.Spec where
  q := 3
  action := action
  pos := by decide
  legal := by
    intro s a w hs ha hw
    have hss : s=0 ∨ s=1 ∨ s=2 := by omega
    have haa : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
    have hww : w=0 ∨ w=1 ∨ w=2 := by omega
    rcases hss with rfl|rfl|rfl <;> rcases haa with rfl|rfl|rfl|rfl <;>
      rcases hww with rfl|rfl|rfl <;> decide

def tape (T n : Nat) : List Nat :=
  (List.range (T+1)).map fun j => if j=0 then 2 else if j≤n then 1 else 0

theorem tape_length (T n : Nat) : (tape T n).length=T+1 := by simp [tape]

theorem tape_read (T n j : Nat) (hj : j≤T) :
    (tape T n).getD j 0=(if j=0 then 2 else if j≤n then 1 else 0) := by
  simp [tape,List.getD_eq_getElem?_getD,List.getElem?_range (by omega : j<T+1)]

theorem tape_init (T : Nat) : (List.replicate (T+1) 0).set 0 2=tape T 0 := by
  apply List.ext_getElem
  · simp [tape]
  · intro i h1 h2
    cases i with
    | zero => simp [tape]
    | succ i =>
      have hi : i+1<T+1 := by simpa [tape] using h2
      simp [tape]

theorem tape_push (T n : Nat) (_hn : n<T) :
    (tape T n).set (n+1) 1=tape T (n+1) := by
  apply List.ext_getElem
  · simp [tape]
  · intro i h1 h2
    have hi : i<T+1 := by simpa [tape] using h2
    by_cases he : i=n+1
    · subst i
      simp [tape]
    · simp [tape,show n+1≠i by omega,show (i≤n)↔i≤n+1 by omega]

theorem tape_pop (T n : Nat) (hn : 0<n) (_hT : n≤T) :
    (tape T n).set n 0=tape T (n-1) := by
  apply List.ext_getElem
  · simp [tape]
  · intro i h1 h2
    have hi : i<T+1 := by simpa [tape] using h2
    by_cases he : i=n
    · subst i
      simp [tape,show n≠0 by omega,show ¬n≤n-1 by omega]
    · simp [tape,show n≠i by omega,show (i≤n)↔i≤n-1 by omega]

theorem set_same (xs : List Nat) (i : Nat) : xs.set i (xs.getD i 0)=xs := by
  by_cases hi : i<xs.length
  · rw [show xs.getD i 0=xs[i] by simp [List.getD_eq_getElem?_getD,hi]]
    simp
  · exact List.set_eq_of_length_le (by omega)

@[simp] theorem set_same_option (xs : List Nat) (i : Nat) :
    xs.set i (xs[i]?.getD 0)=xs := set_same xs i

theorem bit_at (F : Word) (i : Nat) (hi:i<F.length) :
    inputSymbol F (i+1)=bitNat F[i]+1 := by
  simp [inputSymbol,show i+1≤F.length by omega,List.getD_eq_getElem?_getD,hi]

theorem wall_at (F : Word) : inputSymbol F (F.length+1)=3 := by simp [inputSymbol]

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
      cfg T 3 (F.length+1) (F.length+1) (tape T F.length) [true] := by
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
      cfg T 3 (F.length+1) n (tape T n) [true] := by
  have hw : (tape T n).getD n 0=1 := by rw [tape_read _ _ _ hT]; simp [show n≠0 by omega]
  have hset : (tape T n).set n 1=tape T n := by rw [←hw,set_same]
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw,wall_at]
  simp [spec,action,moveInput,moveHead,appendAction,hset]

theorem start_copy (F : Word) (T p : Nat) (hp:p≤F.length) :
    step .search (some (code spec)) F (cfg T 1 (p+1) 0 (tape T 0) []) =
      cfg T 2 (p+1) 0 (tape T 0) [] := by
  have hw : (tape T 0).getD 0 0=2 := by rw [tape_read _ _ _ (by omega)]; simp
  have hset : (tape T 0).set 0 2=tape T 0 := by rw [←hw,set_same]
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw]
  simp [spec,action,moveInput,moveHead,appendAction,Nat.min_eq_right hp,hset]

theorem copy_bit (F : Word) (T p k : Nat) (hp:p+k<F.length) :
    step .search (some (code spec)) F
      (cfg T 2 (p+k+1) 0 (tape T 0) ((F.drop p).take k)) =
      cfg T 2 (p+k+2) 0 (tape T 0) ((F.drop p).take (k+1)) := by
  have hw : (tape T 0).getD 0 0=2 := by rw [tape_read _ _ _ (by omega)]; simp
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),bit_at F (p+k) hp]
  have hk : k<(F.drop p).length := by simp; omega
  have he : (F.drop p)[k]=F[p+k] := by simp [List.getElem_drop]
  have htake : (F.drop p).take (k+1) = (F.drop p).take k ++ [F[p+k]] := by
    rw [List.take_succ_eq_append_getElem hk,he]
  rw [htake]
  cases hb : F[p+k] <;>
    simp [spec,action,bitNat,moveInput,moveHead,appendAction,
      Nat.min_eq_right (show p+k+1≤F.length by omega)]

theorem copy_run (F : Word) (T p k : Nat) (hp:p+k≤F.length) :
    iter (step .search (some (code spec)) F) (cfg T 2 (p+1) 0 (tape T 0) []) k =
      cfg T 2 (p+k+1) 0 (tape T 0) ((F.drop p).take k) := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [iter,ih (by omega)]
    exact copy_bit F T p k (by omega)

theorem copy_end (F : Word) (T p : Nat) :
    step .search (some (code spec)) F (cfg T 2 (F.length+1) 0 (tape T 0) (F.drop p)) =
      cfg T 3 (F.length+1) 0 (tape T 0) (mark (F.drop p)) := by
  have hw : (tape T 0).getD 0 0=2 := by rw [tape_read _ _ _ (by omega)]; simp
  rw [step_live _ _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),wall_at]
  simp [spec,action,moveInput,moveHead,appendAction,mark]

theorem header_none (F : Word) (h : RawParser.readUnaryHeader F=none) :
    ∀ j : Nat, j<F.length → F.getD j false=true := by
  induction F with
  | nil => simp
  | cons b F ih =>
    cases b with
    | false => simp [RawParser.readUnaryHeader] at h
    | true =>
      cases hf : RawParser.readUnaryHeader F with
      | some x => simp [RawParser.readUnaryHeader,hf] at h
      | none =>
        intro j hj
        cases j with
        | zero => rfl
        | succ j => exact ih hf j (by simpa using hj)

theorem header_prefix (n : Nat) (tail : Word) (j : Nat) (hj:j<n) :
    (List.replicate n true ++ false::tail).getD j false=true := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hj : j<(List.replicate n true).length),hj]

theorem header_delimiter (n : Nat) (tail : Word) :
    (List.replicate n true ++ false::tail)[n]'(by simp) = false := by simp

theorem good_run (n : Nat) (tail : Word) (T : Nat) (hn:n≤tail.length)
    (hT : (List.replicate n true ++ false::tail).length<T) :
    let F := List.replicate n true ++ false::tail
    iter (step .search (some (code spec)) F) (cfg T 0 0 0 (List.replicate (T+1) 0) []) (F.length+3) =
      cfg T 3 (F.length+1) 0 (tape T 0) (mark (tail.drop n)) := by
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
  have hc := start_copy F T (2*n+1) hp
  have hcopy := copy_run F T (2*n+1) (F.length-(2*n+1)) (by omega)
  have hcopy' : iter f (cfg T 2 (2*n+2) 0 (tape T 0) []) (F.length-(2*n+1)) =
      cfg T 2 (F.length+1) 0 (tape T 0) (F.drop (2*n+1)) := by
    rw [←List.length_drop (i:=2*n+1) (l:=F),List.take_length] at hcopy
    have hlen' : (F.drop (2*n+1)).length=F.length-(2*n+1) := by simp
    rw [hlen'] at hcopy
    simpa [f,show 2*n+1+1=2*n+2 by omega,show 2*n+1+(F.length-(2*n+1))+1=F.length+1 by omega] using hcopy
  have hend := copy_end F T (2*n+1)
  have hdrop : F.drop (2*n+1)=tail.drop n := by
    simp [F,List.drop_append,show 2*n+1-n=n+1 by omega,show n-(2*n+1)=0 by omega]
  change iter f _ _ = _
  rw [show F.length+3=(n+1)+1+n+1+(F.length-(2*n+1))+1 by omega,
    iter_add,iter_add,iter_add,iter_add,iter_add,hpre,
    show iter f (cfg T 0 (n+1) (n+1) (tape T n) []) 1=cfg T 1 (n+2) n (tape T n) [] from hd,
    hskip,show iter f (cfg T 1 (2*n+2) 0 (tape T 0) []) 1=cfg T 2 (2*n+2) 0 (tape T 0) [] from hc,hcopy']
  change step .search (some (code spec)) F (cfg T 2 (F.length+1) 0 (tape T 0) (F.drop (2*n+1)))=_
  rw [hend,hdrop]

theorem truncated_run (n : Nat) (tail : Word) (T : Nat) (hn:tail.length<n)
    (hT : (List.replicate n true ++ false::tail).length<T) :
    let F := List.replicate n true ++ false::tail
    iter (step .search (some (code spec)) F) (cfg T 0 0 0 (List.replicate (T+1) 0) []) (F.length+2) =
      cfg T 3 (F.length+1) (n-tail.length) (tape T (n-tail.length)) [true] := by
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
      cfg T 3 (F.length+1) (F.length+1) (tape T F.length) [true] := by
  rw [iter,header_scan F T F.length (by omega) (by omega) (header_none F h),missing_delimiter _ _ hT]

theorem right_semantics (F : Word) :
    right F = match RawParser.readUnaryHeader F with
      | none => []
      | some (n,tail) => if n≤tail.length then tail.drop n else [] := by
  unfold right RawParser.readPair
  have hs : RawParser.stripMarker (mark F)=some F := (RawParser.stripMarker_iff _ _).mpr rfl
  rw [hs]
  cases h : RawParser.readUnaryHeader F with
  | none => simp [h]
  | some p => obtain ⟨n,tail⟩ := p; simp [h]; split <;> rfl

theorem right_rep : WRep right := by
  refine ⟨routine spec 1,fun F => ?_⟩
  rw [right_semantics]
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
      change searchValue (routine spec 1) (mark F)=mark (tail.drop n)
      apply routine_correct spec 1 F (tail.drop n) (F.length+3) (F.length+1) 0 (tape T 0)
      · rw [show 1+1=2 by decide,pow_two]; simp only [Nat.add_mul,Nat.mul_add]; omega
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

#print axioms tape_init
#print axioms tape_push
#print axioms tape_pop
#print axioms header_scan
#print axioms skip_run
#print axioms copy_run
#print axioms good_run
#print axioms truncated_run
#print axioms missing_run
#print axioms right_rep
end ATG.PaperII.PCMRight
