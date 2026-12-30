import Std

namespace QueryUniverse2639

/-- Reachability along any hypothetical Boolean answer sequence. -/
inductive Reachable {S : Type} (init : S) (step : S → Bool → S) : S → Prop where
  | initial : Reachable init step init
  | next {s : S} (h : Reachable init step s) (b : Bool) :
      Reachable init step (step s b)

def QPossible {S Q : Type} (init : S) (step : S → Bool → S)
    (query : S → Q) (q : Q) : Prop :=
  ∃ s, Reachable init step s ∧ query s = q

def run {S Q : Type} (init : S) (step : S → Bool → S)
    (query : S → Q) (ans : Q → Bool) : Nat → S
  | 0 => init
  | t+1 => let s := run init step query ans t; step s (ans (query s))

theorem run_reachable {S Q : Type} (init : S) (step : S → Bool → S)
    (query : S → Q) (ans : Q → Bool) (t : Nat) :
    Reachable init step (run init step query ans t) := by
  induction t with
  | zero => exact .initial
  | succ t ih => exact .next ih _

/-- Completeness of a retained query pack requires no deterministic enumeration
of all reachable paths. An existential missing row with certified path suffices.
The local append capacity is where an actual paid bound is needed. -/
theorem maximal_old_pack_covers {Q : Type} (possible old : Q → Prop)
    (retained : List Q → Prop) (l : List Q) (hret : retained l)
    (valid : l.Nodup ∧ ∀ q ∈ l, possible q)
    (reflect : (∃ q, possible q ∧ q ∉ l) →
      ∃ q, old q ∧ possible q ∧ q ∉ l)
    (append : ∀ q, old q → possible q → q ∉ l → retained (q :: l))
    (maximal : ∀ p, retained p → p.Nodup →
      (∀ q ∈ p, possible q) → p.length ≤ l.length) :
    ∀ q, possible q → q ∈ l := by
  intro q hq
  apply Classical.byContradiction
  intro hm
  obtain ⟨r,ho,hr,hn⟩ := reflect ⟨q,hq,hm⟩
  have hnodup : (r::l).Nodup := List.nodup_cons.mpr ⟨hn,valid.1⟩
  have hvalid : ∀ z ∈ r::l, possible z := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h
    · exact hr
    · exact valid.2 z h
  have hmax := maximal (r::l) (append r ho hr hn) hnodup hvalid
  simp at hmax
  omega

theorem covers_and_correct_run {S Q : Type} (init : S) (step : S → Bool → S)
    (query : S → Q) (truth table : Q → Bool) (l : List Q)
    (cover : ∀ q, QPossible init step query q → q ∈ l)
    (correct : ∀ q ∈ l, table q = truth q) :
    ∀ t, run init step query table t = run init step query truth t := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [run]
    have hq := cover _ ⟨run init step query table t,
      run_reachable init step query table t, rfl⟩
    rw [correct _ hq, ih]

/-- Distinct query cover avoids the exponential history count:
one answer table suffices for arbitrary polynomially many steps. -/
theorem output_from_local_pack {S Q O : Type} (init : S) (step : S → Bool → S)
    (query : S → Q) (truth table : Q → Bool) (l : List Q)
    (cover : ∀ q, QPossible init step query q → q ∈ l)
    (correct : ∀ q ∈ l, table q = truth q)
    (out : S → O) (t : Nat) :
    out (run init step query table t) = out (run init step query truth t) := by
  rw [covers_and_correct_run init step query truth table l cover correct]

#print axioms run_reachable
#print axioms maximal_old_pack_covers
#print axioms covers_and_correct_run
#print axioms output_from_local_pack
end QueryUniverse2639
