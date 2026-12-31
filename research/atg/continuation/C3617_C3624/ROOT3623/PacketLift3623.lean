import PacketKernel3623
namespace ROOT3623
open MvPolynomial
variable {σ F K : Type*} [Field F] [Field K] [Algebra F K]

def liftOp : Op σ F → Op σ K
  | .ax i => .ax i
  | .var i x => .var i x
  | .lin i j a b => .lin i j (algebraMap F K a) (algebraMap F K b)

noncomputable def liftLine (l : Line σ F) : Line σ K :=
  ⟨liftOp l.op,MvPolynomial.map (algebraMap F K) l.p⟩

theorem expected_lift (A db : List (MvPolynomial σ F)) (op : Op σ F) :
    expected (A.map (MvPolynomial.map (algebraMap F K)))
      (db.map (MvPolynomial.map (algebraMap F K))) (liftOp op)
    = (expected A db op).map (MvPolynomial.map (algebraMap F K)) := by
  cases op with
  | ax i => simp [liftOp,expected]
  | var i x =>
    simp only [liftOp,expected,List.getElem?_map]
    cases h : db[i]? <;> simp [h]
  | lin i j a b =>
    simp only [liftOp,expected,List.getElem?_map]
    cases hi : db[i]? <;> cases hj : db[j]? <;> simp [hi,hj]

theorem run_lift_success [DecidableEq (MvPolynomial σ F)]
    [DecidableEq (MvPolynomial σ K)] (A : List (MvPolynomial σ F))
    (ls : List (Line σ F)) (db out : List (MvPolynomial σ F))
    (h : run A ls db = some out) :
    run (A.map (MvPolynomial.map (algebraMap F K)))
      (ls.map liftLine) (db.map (MvPolynomial.map (algebraMap F K))) =
      some (out.map (MvPolynomial.map (algebraMap F K))) := by
  induction ls generalizing db with
  | nil =>
    have he : db=out := by simpa [run] using h
    simp [run,he]
  | cons l ls ih =>
    by_cases hl : expected A db l.op = some l.p
    · have hh : run A ls (db++[l.p]) = some out := by simpa [run,hl] using h
      have ht := ih (db++[l.p]) hh
      have hq : expected (A.map (MvPolynomial.map (algebraMap F K)))
        (db.map (MvPolynomial.map (algebraMap F K))) (liftLine l).op =
        some (liftLine l).p := by
        simp [liftLine,expected_lift,hl]
      rw [List.map_cons, run, if_pos hq]
      simpa [liftLine] using ht
    · simp [run,hl] at h

theorem verify_lift [DecidableEq (MvPolynomial σ F)]
    [DecidableEq (MvPolynomial σ K)] (A : List (MvPolynomial σ F))
    (ls : List (Line σ F)) (h : verify A ls = true) :
    verify (A.map (MvPolynomial.map (algebraMap F K))) (ls.map liftLine) = true := by
  unfold verify at h ⊢
  cases hr : run A ls [] with
  | none => simp [hr] at h
  | some db =>
    have hh : db.getLast? = some 1 := by simpa [hr] using h
    have ht := run_lift_success (K:=K) A ls [] db hr
    have ht' : run (A.map (MvPolynomial.map (algebraMap F K))) (ls.map liftLine) [] = some (db.map (MvPolynomial.map (algebraMap F K))) := by simpa using ht
    rw [ht']
    simp [List.getLast?_map,hh]

theorem verifyNS_lift [DecidableEq (MvPolynomial σ F)]
    [DecidableEq (MvPolynomial σ K)] {m : Nat}
    (A G : Fin m → MvPolynomial σ F) (h : verifyNS A G = true) :
    verifyNS (fun i => MvPolynomial.map (algebraMap F K) (A i))
      (fun i => MvPolynomial.map (algebraMap F K) (G i)) = true := by
  have hh : (∑ i, G i * A i) = 1 := by simpa [verifyNS] using h
  have ht := congrArg (MvPolynomial.map (algebraMap F K)) hh
  simpa [verifyNS] using ht

#print axioms expected_lift
#print axioms run_lift_success
#print axioms verify_lift
#print axioms verifyNS_lift
end ROOT3623
