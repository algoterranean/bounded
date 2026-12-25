import PaperIVSeries1078Capped

/-! Actual adaptive ultra-Liouville coefficient algorithm.
No stage computes either uncapped decimal power, even on a failed
comparison: the genuine next denominator is the two-stage capped
result when below the threshold. This is a literal finite Nat program,
independent of the real slope definition. -/
namespace ATG.PaperIVSeries1079

open ATG.PaperIVSeries1078
open ATG.PaperIVSeries1077

def cap (n q : Nat) : Nat := 2*(n+1)*q+1

structure Row where
  p : Nat
  q : Nat
  inner : Nat
  outer : Nat
deriving DecidableEq, Repr

def stageRow (n p q : Nat) : Row :=
  let C := cap n q
  let x := capPow C 10 q
  ⟨p,q,x,capPow C 10 x⟩

def passed (n : Nat) (r : Row) : Bool :=
  r.outer == cap n r.q

def nextP (r : Row) : Nat := r.p*(r.outer/r.q)+1

def nextQ (r : Row) : Nat := r.outer

structure Result where
  rows : List Row
  completed : Bool
  bit : Nat
deriving Repr

/-- Both stages use actual capped power results. A failed step advances
only to the returned bounded next denominator, never building an
uncapped exponential. Each recursive call consumes one unit of fuel. -/
def loop (n : Nat) : Nat → Nat → Nat → Result
  | 0,p,q =>
    let r := stageRow n p q
    if passed n r then ⟨[r],true,ratWord p q n⟩
    else ⟨[r],false,0⟩
  | f+1,p,q =>
    let r := stageRow n p q
    if passed n r then ⟨[r],true,ratWord p q n⟩
    else
      let out := loop n f (nextP r) (nextQ r)
      ⟨r::out.rows,out.completed,out.bit⟩

def checkerResult (n : Nat) : Result :=
  loop n (Nat.size (n+1)+1) 1 10

def checkerBit (n : Nat) : Nat := (checkerResult n).bit

/-- The stage comparator materializes exactly a clipped next denominator. -/
theorem stage_outer_exact (n p q : Nat) :
    (stageRow n p q).outer = min (cap n q) (10^(10^q)) := by
  change capPow (cap n q) 10 (capPow (cap n q) 10 q) = _
  rw [capPow_exact (cap n q) 10 q,capPow_decimal_exp_cap]

theorem stage_pass_exact (n p q : Nat) :
    passed n (stageRow n p q) = true ↔ ultraExceeds q (2*(n+1)*q)=true := by
  rfl

theorem stage_failed_outer (n p q : Nat)
    (h : passed n (stageRow n p q) = false) :
    (stageRow n p q).outer = 10^(10^q) := by
  have hfail : ¬ (2*(n+1)*q < 10^(10^q)) := by
    intro hlt
    have ht := (ultraExceeds_exact q _).mpr hlt
    rw [← stage_pass_exact n p q,h] at ht
    contradiction
  rw [stage_outer_exact,min_eq_right]
  unfold cap
  omega

/-- On a failed actual comparator, the next pair is precisely the
literal mathematical ultra schedule update. -/
theorem stage_failed_schedule (n j : Nat)
    (h : passed n (stageRow n (ultraNum j) (ultraDen j)) = false) :
    nextP (stageRow n (ultraNum j) (ultraDen j)) = ultraNum (j+1) ∧
    nextQ (stageRow n (ultraNum j) (ultraDen j)) = ultraDen (j+1) := by
  have hn := stage_failed_outer n (ultraNum j) (ultraDen j) h
  change (stageRow n (ultraNum j) (ultraDen j)).outer = ultraDen (j+1) at hn
  have hq := ultra_den_step j
  have hdiv : ultraDen (j+1)/ultraDen j = 10^(ultraExp (j+1)-ultraExp j) := by
    rw [hq,Nat.mul_div_cancel_left _ (ultra_den_pos j)]
  constructor
  · unfold nextP
    rw [hn]
    change ultraNum j*(ultraDen (j+1)/ultraDen j)+1 = _
    rw [hdiv]
    rfl
  · exact hn

theorem stage_pass_schedule (n j : Nat)
    (h : passed n (stageRow n (ultraNum j) (ultraDen j)) = true) :
    ratWord (ultraNum j) (ultraDen j) n = mechanicalWord ultraSchedule.slope n :=
  (ultra_checker_success j n ((stage_pass_exact n _ _).mp h)).symm

/-- Success by the last permitted schedule stage implies the actual
recursive program completes and its genuine bit equals the independently
constructed real mechanical word. No assumed intermediate pair list. -/
theorem loop_correct_from (n j fuel : Nat)
    (hstop : passed n (stageRow n (ultraNum (j+fuel)) (ultraDen (j+fuel))) = true) :
    (loop n fuel (ultraNum j) (ultraDen j)).completed = true ∧
    (loop n fuel (ultraNum j) (ultraDen j)).bit = mechanicalWord ultraSchedule.slope n := by
  induction fuel generalizing j with
  | zero =>
      have hs : passed n (stageRow n (ultraNum j) (ultraDen j))=true := by simpa using hstop
      simp [loop,hs,stage_pass_schedule n j hs]
  | succ f ih =>
      by_cases hs : passed n (stageRow n (ultraNum j) (ultraDen j))=true
      · simp [loop,hs,stage_pass_schedule n j hs]
      · have hf : passed n (stageRow n (ultraNum j) (ultraDen j))=false := by
          exact Bool.eq_false_iff.mpr hs
        have hn := stage_failed_schedule n j hf
        have hstop' : passed n (stageRow n (ultraNum (j+1+f)) (ultraDen (j+1+f)))=true := by
          have he : j+1+f=j+(f+1) := by omega
          rw [he]
          exact hstop
        have hr := ih (j+1) hstop'
        simp only [loop,hf,Bool.false_eq_true,if_false,hn.1,hn.2]
        exact hr

/-- The fixed binary-length fuel is sufficient; the actual checker never
uses its zero-fuel failure default on any standard input index. -/
theorem checker_correct (n : Nat) :
    (checkerResult n).completed = true ∧
    checkerBit n = mechanicalWord ultraSchedule.slope n := by
  have hs : passed n
      (stageRow n (ultraNum (0+(Nat.size (n+1)+1))) (ultraDen (0+(Nat.size (n+1)+1))))=true := by
    rw [Nat.zero_add]
    exact (stage_pass_exact n _ _).mpr (ultra_comparator_eventually_passes n)
  exact loop_correct_from n 0 (Nat.size (n+1)+1) hs

/-- Same actual checker bit is matched on the binary horizon by the
literal rational periodic representation. This removes the real-valued
slope oracle from both sides of the finite comparison theorem. -/
theorem checker_binary_horizon (j c : Nat) (hj : c≤j) :
    ∀ n≤2^(ultraDen j^c), checkerBit n = ratWord (ultraNum j) (ultraDen j) n := by
  intro n hn
  rw [(checker_correct n).2,ultra_binary_agreement j c hj n hn]

/-- Finite log relation: each row is literally recomputable; intermediate
rows fail their bounded comparison and point to the next pair; the
last row passes and returns its exact quotient difference. -/
def ValidLog (n p q : Nat) (bit : Nat) : List Row → Prop
  | [] => False
  | [r] => r=stageRow n p q ∧ passed n r=true ∧ bit=ratWord p q n
  | r::s::rs => r=stageRow n p q ∧ passed n r=false ∧
      ValidLog n (nextP r) (nextQ r) bit (s::rs)

theorem loop_nonempty (n f p q : Nat) : (loop n f p q).rows ≠ [] := by
  cases f <;> simp only [loop] <;> split <;> simp

theorem loop_log_checked (n f p q : Nat)
    (h : (loop n f p q).completed=true) :
    ValidLog n p q (loop n f p q).bit (loop n f p q).rows := by
  induction f generalizing p q with
  | zero =>
    by_cases hs : passed n (stageRow n p q)=true
    · simp [loop,hs,ValidLog]
    · simp [loop,hs] at h
  | succ f ih =>
    let r := stageRow n p q
    by_cases hs : passed n r = true
    · simp [loop,r,hs,ValidLog]
    · have hf : passed n r=false := Bool.eq_false_iff.mpr hs
      let out := loop n f (nextP r) (nextQ r)
      have hout : out.completed=true := by
        simpa only [loop,show passed n (stageRow n p q)=false from hf,
          Bool.false_eq_true,if_false] using h
      have hr := ih (nextP r) (nextQ r) hout
      have hne := loop_nonempty n f (nextP r) (nextQ r)
      have hform : (loop n (f+1) p q) = ⟨r::out.rows,out.completed,out.bit⟩ := by
        simp only [loop,show passed n (stageRow n p q)=false from hf,Bool.false_eq_true,if_false]
        rfl
      rw [hform]
      change ValidLog n p q out.bit (r::out.rows)
      cases heq : out.rows with
      | nil => exact (hne heq).elim
      | cons s rs =>
        change r=stageRow n p q ∧ passed n r=false ∧ ValidLog n (nextP r) (nextQ r) out.bit (s::rs)
        exact ⟨rfl,hf,by simpa only [out,heq] using hr⟩

theorem checker_log_checked (n : Nat) :
    ValidLog n 1 10 (checkerBit n) (checkerResult n).rows :=
  loop_log_checked n _ _ _ (checker_correct n).1

theorem loop_log_length (n f p q : Nat) :
    (loop n f p q).rows.length ≤ f+1 := by
  induction f generalizing p q with
  | zero => simp only [loop]; split <;> simp
  | succ f ih =>
    simp only [loop]
    split
    · simp
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih _ _)

theorem checker_log_length (n : Nat) :
    (checkerResult n).rows.length ≤ Nat.size (n+1)+2 :=
  loop_log_length n _ _ _

end ATG.PaperIVSeries1079
