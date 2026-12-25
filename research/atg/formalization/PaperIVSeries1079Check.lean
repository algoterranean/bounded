import PaperIVSeries1079ModelReady

/-! Executable Boolean local checkers for the actual target certificate.
The validated relation is thus not an opaque proposition or a real
number comparison. -/
namespace ATG.PaperIVSeries1079
open ATG.PaperIVSeries1078
open ATG.PaperIVSeries1077

def checkPow (C b e v : Nat) : List PowRow → Bool
  | [] => false
  | r::rs =>
    (r.exponent == e) && (r.value == v) &&
    (if e=0 then rs.isEmpty && (r.child==0) && (r.square==0) && (v==min C 1)
     else (r.square==capMul C r.child r.child) &&
       (v==(if e%2=0 then r.square else capMul C r.square (min C b))) &&
       checkPow C b (e/2) r.child rs)

theorem checkPow_exact (C b e v : Nat) (rs : List PowRow) :
    checkPow C b e v rs = true ↔ ValidPow C b e v rs := by
  induction rs generalizing e v with
  | nil => simp [checkPow,ValidPow]
  | cons r rs ih =>
    by_cases h : e=0
    · simp [checkPow,ValidPow,h,Bool.and_eq_true,List.isEmpty_iff,and_assoc]
    · simp [checkPow,ValidPow,h,Bool.and_eq_true,ih,and_assoc]

def checkStage (n p q : Nat) (w : StageWitness) : Bool :=
  (w.row.p==p) && (w.row.q==q) &&
  checkPow (cap n q) 10 q w.row.inner w.innerTrace &&
  checkPow (cap n q) 10 w.row.inner w.row.outer w.outerTrace

theorem checkStage_exact (n p q : Nat) (w : StageWitness) :
    checkStage n p q w=true ↔ ValidStage n p q w := by
  simp [checkStage,ValidStage,Bool.and_eq_true,checkPow_exact,and_assoc]

def checkLog (n p q bit : Nat) : List StageWitness → Bool
  | [] => false
  | [w] => checkStage n p q w && passed n w.row && (bit==ratWord p q n)
  | w::z::zs => checkStage n p q w && !(passed n w.row) &&
      checkLog n (nextP w.row) (nextQ w.row) bit (z::zs)

theorem checkLog_exact (n p q bit : Nat) (ws : List StageWitness) :
    checkLog n p q bit ws=true ↔ TraceLog n p q bit ws := by
  induction ws generalizing p q with
  | nil => simp [checkLog,TraceLog]
  | cons w ws ih =>
    cases ws with
    | nil => simp [checkLog,TraceLog,Bool.and_eq_true,checkStage_exact,and_assoc]
    | cons z zs =>
      simp [checkLog,TraceLog,Bool.and_eq_true,checkStage_exact,ih,and_assoc]

/-- Executable verification of the actual target certificate succeeds
and every passing supplied certificate returns the actual unique bit. -/
theorem checker_boolean_total_sound (n : Nat) :
    checkLog n 1 10 (checkerBit n) (checkerWitness n)=true ∧
    ∀ b w, checkLog n 1 10 b w=true → b=checkerBit n := by
  exact ⟨(checkLog_exact _ _ _ _ _).mpr (checker_witness_valid n),
    fun b w h=>checker_witness_sound n b w ((checkLog_exact _ _ _ _ _).mp h)⟩

end ATG.PaperIVSeries1079
