import FieldDescent3615
import Mathlib.Data.List.GetD
namespace ROOT3623
open MvPolynomial ROOT3615
variable {σ F K : Type*} [Field F] [Field K] [Algebra F K]

/-- Instructions on actual expanded polynomial lines, not semantic truth tables. -/
inductive Op (σ K : Type*)
  | ax (i : Nat)
  | var (i : Nat) (x : σ)
  | lin (i j : Nat) (a b : K)

structure Line (σ K : Type*) [Field K] where
  op : Op σ K
  p : MvPolynomial σ K

noncomputable def expected (A db : List (MvPolynomial σ K)) : Op σ K → Option (MvPolynomial σ K)
  | .ax i => A[i]?
  | .var i x => (db[i]?).map (fun p => X x * p)
  | .lin i j a b => do
      let p ← db[i]?
      let q ← db[j]?
      return C a * p + C b * q

theorem expected_sound (A db : List (MvPolynomial σ K))
    (hdb : ∀ p ∈ db, PC {x | x ∈ A} p)
    (op : Op σ K) (p : MvPolynomial σ K)
    (h : expected A db op = some p) : PC {x | x ∈ A} p := by
  cases op with
  | ax i =>
    apply PC.ax
    exact List.mem_of_getElem? h
  | var i x =>
    cases hx : db[i]? with
    | none => simp [expected,hx] at h
    | some q =>
      have h' : X x * q = p := by simpa [expected,hx] using h
      rw [←h']
      exact PC.var q x (hdb q (List.mem_of_getElem? hx))
  | lin i j a b =>
    cases hi : db[i]? with
    | none => simp [expected,hi] at h
    | some q =>
      cases hj : db[j]? with
      | none => simp [expected,hi,hj] at h
      | some r =>
        have h' : C a * q + C b * r = p := by simpa [expected,hi,hj] using h
        rw [←h']
        exact PC.lin q r a b (hdb q (List.mem_of_getElem? hi)) (hdb r (List.mem_of_getElem? hj))

/-- Deterministic list verifier once coefficient equality is supplied. -/
noncomputable def run [DecidableEq (MvPolynomial σ K)] (A : List (MvPolynomial σ K)) :
    List (Line σ K) → List (MvPolynomial σ K) → Option (List (MvPolynomial σ K))
  | [], db => some db
  | l::ls, db =>
      if expected A db l.op = some l.p
      then run A ls (db ++ [l.p])
      else none

theorem run_sound [DecidableEq (MvPolynomial σ K)]
    (A : List (MvPolynomial σ K)) (ls : List (Line σ K))
    (db out : List (MvPolynomial σ K))
    (hdb : ∀ p ∈ db, PC {x | x ∈ A} p)
    (h : run A ls db = some out) : ∀ p ∈ out, PC {x | x ∈ A} p := by
  induction ls generalizing db with
  | nil =>
    have h' : db=out := by simpa [run] using h
    simpa [←h'] using hdb
  | cons l ls ih =>
    by_cases hl : expected A db l.op = some l.p
    · have hs : run A ls (db ++ [l.p]) = some out := by simpa [run,hl] using h
      apply ih _ (fun p hp => ?_) hs
      rcases List.mem_append.mp hp with hp|hp
      · exact hdb p hp
      · have he : p=l.p := by simpa using hp
        rw [he]
        exact expected_sound A db hdb l.op l.p hl
    · simp [run,hl] at h

noncomputable def verify [DecidableEq (MvPolynomial σ K)] (A : List (MvPolynomial σ K))
    (ls : List (Line σ K)) : Bool :=
  match run A ls [] with
  | none => false
  | some db => decide (db.getLast? = some 1)

theorem verify_sound [DecidableEq (MvPolynomial σ K)]
    (A : List (MvPolynomial σ K)) (ls : List (Line σ K))
    (h : verify A ls = true) : PC {x | x ∈ A} 1 := by
  unfold verify at h
  cases hr : run A ls [] with
  | none => simp [hr] at h
  | some db =>
    have hl : db.getLast? = some 1 := by simpa [hr] using h
    apply run_sound A ls [] db (by simp) hr
    exact List.mem_of_getLast? hl

theorem verify_descend [DecidableEq (MvPolynomial σ K)]
    (A : List (MvPolynomial σ F)) (ls : List (Line σ K))
    (h : verify (A.map (MvPolynomial.map (algebraMap F K))) ls = true) :
    PC {x | x ∈ A} 1 := by
  have hs := verify_sound _ _ h
  have he : {x | x ∈ A.map (MvPolynomial.map (algebraMap F K))}
      = MvPolynomial.map (algebraMap F K) '' {x | x ∈ A} := by
    ext x
    simp [List.mem_map]
  rw [he] at hs
  exact pc_descends_any_field _ hs

/-- An explicit polynomial list paired with all the unchanged generators. -/
noncomputable def verifyNS [DecidableEq (MvPolynomial σ K)] {m : Nat}
    (A G : Fin m → MvPolynomial σ K) : Bool :=
  decide ((∑ i, G i * A i) = 1)

theorem verifyNS_descend [DecidableEq (MvPolynomial σ K)] {m : Nat}
    (A : Fin m → MvPolynomial σ F) (G : Fin m → MvPolynomial σ K)
    (h : verifyNS (fun i => MvPolynomial.map (algebraMap F K) (A i)) G = true) :
    ∃ H : Fin m → MvPolynomial σ F, (∑ i, H i * A i) = 1 ∧
        ∀ i, (H i).support ⊆ (G i).support := by
  have hh : (∑ i, G i * MvPolynomial.map (algebraMap F K) (A i)) = 1 := by
    simpa [verifyNS] using h
  exact ns_descends_any_field Finset.univ A G hh

#print axioms expected_sound
#print axioms run_sound
#print axioms verify_sound
#print axioms verify_descend
#print axioms verifyNS_descend
end ROOT3623
