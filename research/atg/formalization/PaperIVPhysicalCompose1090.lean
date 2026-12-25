import PaperIVPhysicalArithmetic1090
import PNP.TM.Combinators
namespace ATG.PaperIVPhysical1090
open PNP.TM

/-- Scan precisely the three real cells of each row, stopping before the
first tail cell. A suffix may contain more rows or another representation. -/
theorem physical_prefix (rule : ScanRule) (x y : List Bool) (L R : List Symbol) (c : Bool)
    (h : x.length=y.length) :
    steps (scanMachine rule) (startAt L (prepareRows x y++R) c) (3*x.length) =
      startAt ((filledRows rule x y c).reverse++L) R (finalControl rule x y c) := by
  induction x generalizing y L c with
  | nil =>
    cases y with
    | nil => simp [prepareRows,filledRows,finalControl]
    | cons => simp at h
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      have hxy : xs.length=ys.length := by simpa using h
      simp only [prepareRows,List.length_cons,filledRows,finalControl,List.cons_append]
      rw [show 3*(xs.length+1)=3+3*xs.length by omega,steps_add,physical_row]
      rw [ih ys _ _ hxy]
      simp [List.reverse_cons,List.append_assoc]

theorem halted_frozen {n : Nat} (M : TM n) (s : Config n) (h : s.IsHalted) (k : Nat) :
    steps M s k=s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [steps_succ,ih,halted_stays h]

theorem running_prefix_before {n : Nat} (M : TM n) (s : Config n) (j i : Nat)
    (hi : i≤j) (h : ∃ q,(steps M s j).state=.running q) :
    ∃ q,(steps M s i).state=.running q := by
  cases hs : (steps M s i).state with
  | running q => exact ⟨q,rfl⟩
  | halted b =>
    obtain ⟨q,hq⟩ := h
    have he : steps M s j=steps M s i := by
      rw [show j=i+(j-i) by omega,steps_add,halted_frozen M _ ⟨b,hs⟩]
    rw [he,hs] at hq
    contradiction

theorem first_running (rule : ScanRule) (x y : List Bool) (h : x.length=y.length) (i : Nat)
    (hi : i≤3*x.length) :
    ∃ q,(steps (scanMachine rule) (initConfig (scanMachine rule) (prepareBits x y)) i).state=.running q := by
  have hp := physical_prefix rule x y [] [] false h
  rw [List.append_nil] at hp
  rw [init_eq]
  apply running_prefix_before _ _ _ _ hi
  rw [hp]
  exact ⟨q0 (finalControl rule x y false),rfl⟩

theorem seq_finish_step {m : Nat} (rule : ScanRule) (M : TM m)
    (L : List Symbol) (c : Bool) :
    step (seq (scanMachine rule) M)
      ⟨.running (liftFinLeft m (q0 c)),tapeAt L []⟩ =
      ⟨.running (liftFinRight 10 M.start),(finishAt L c).tape⟩ := by
  rw [step_seq_redirect]
  · cases c <;> rfl
  · cases c <;> rfl

/-- Exact sequential native handoff: the next arbitrary PNP machine sees
the literal tape produced by the pass, at its own start state. The
redirection consumes the same final physical transition, not a hidden
additional pass or mathematical conversion of the tape. -/
theorem native_scan_seq {m : Nat} (rule : ScanRule) (M : TM m)
    (x y : List Bool) (h : x.length=y.length) (k : Nat) :
    let post := finishAt ((filledRows rule x y false).reverse++[]) (finalControl rule x y false)
    let next := steps M ⟨.running M.start,post.tape⟩ k
    steps (seq (scanMachine rule) M) (initConfig (seq (scanMachine rule) M) (prepareBits x y))
      (3*x.length+1+k) =
      ⟨liftStateRight 10 next.state,next.tape⟩ := by
  dsimp only
  let start := initConfig (scanMachine rule) (prepareBits x y)
  have hs : initConfig (seq (scanMachine rule) M) (prepareBits x y)=
      ⟨liftStateLeft m start.state,start.tape⟩ := rfl
  have hrun (i : Nat) (hi:i≤3*x.length) :=
    first_running rule x y h i hi
  have hprefix := steps_seq_left_match (scanMachine rule) M start (3*x.length) hrun
  have hphysical : steps (scanMachine rule) start (3*x.length)=
      startAt ((filledRows rule x y false).reverse++[]) [] (finalControl rule x y false) := by
    change steps (scanMachine rule) (initConfig (scanMachine rule) (prepareBits x y)) (3*x.length)=_
    rw [init_eq]
    simpa using physical_prefix rule x y [] [] false h
  rw [hphysical] at hprefix
  rw [hs,steps_add,steps_succ,hprefix]
  change steps (seq (scanMachine rule) M) (step (seq (scanMachine rule) M)
    ⟨.running (liftFinLeft m (q0 (finalControl rule x y false))),
      tapeAt ((filledRows rule x y false).reverse++[]) []⟩) k=_
  rw [seq_finish_step]
  exact steps_seq_right_match (scanMachine rule) M ⟨.running M.start,
    (finishAt ((filledRows rule x y false).reverse++[]) (finalControl rule x y false)).tape⟩ k

#print axioms physical_prefix
#print axioms halted_frozen
#print axioms running_prefix_before
#print axioms first_running
#print axioms seq_finish_step
#print axioms native_scan_seq
end ATG.PaperIVPhysical1090
