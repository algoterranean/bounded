import PaperII
namespace R2809
open ATG.PaperII

def taut : Word := encodeCNF [[⟨0,true⟩,⟨0,false⟩]]
def sat : Word := encodeCNF [[⟨0,true⟩]]
def unsat : Word := encodeCNF [[⟨0,true⟩],[⟨0,false⟩]]
def wit (b : Bool) : Word := [b,true]

theorem true_two_witnesses :
    RawParser.verify taut (wit false)=true ∧
    RawParser.verify taut (wit true)=true := by decide

theorem actual_sat_and_unsat :
    RawParser.verify sat (wit true)=true ∧
    RawParser.verify unsat (wit false)=false ∧
    RawParser.verify unsat (wit true)=false := by decide

theorem actual_distinct : sat≠unsat := by decide

def next (stopped bit : Bool) : Word :=
    if stopped && bit then unsat else sat

-- Actual same-shape valid witness replies differ in the next raw
-- candidate exactly when the bounded simulated program has halted.
theorem dependence_iff (stop : Bool) :
    (next stop false ≠ next stop true) ↔ stop=true := by
  cases stop <;> simp [next,actual_distinct]

-- Uniform semantic dependence reduces to existence of a stopping
-- stage. Computability-theoretic hardness is the external halting
-- reduction, not a Lean encoding of Turing universality.
theorem all_d_independent_iff (stop : Nat→Bool) :
    (∀ d,next (stop d) false=next (stop d) true) ↔
    (∀ d,stop d=false) := by
  constructor
  · intro h d
    cases hs:stop d with
    | false=>rfl
    | true=>exact False.elim (((dependence_iff _).mpr hs) (h d))
  · intro h d
    simp [h d,next]

-- A designated disjunct can always be appended without affecting a
-- winning source; deleting it from this particular gated pair wins
-- exactly at the nonhalting degrees. The original native NO signs
-- and physical records are tested separately; Bool polarity here.
theorem deletion_iff (stop : Nat→Bool) :
    (∀ d, RawParser.verify (next (stop d) true)
       (wit true)=true) ↔ (∀ d,stop d=false) := by
  constructor
  · intro h d
    cases hs:stop d with
    | false=>rfl
    | true=>
      have bad:=h d
      simp [hs,next,actual_sat_and_unsat.2.2] at bad
  · intro h d
    simp [next,h d,actual_sat_and_unsat.1]

/-- Exact syntactic cone-pruning: DAG edges point to strictly earlier
term occurrences; live is backwards closed. Extensional evaluation
on dependencies implies every live value unchanged when dead nodes
are discarded/replaced. -/
theorem prune_cone {α : Type} (edge : Nat→Nat→Prop) (live : Nat→Prop)
    (v v' : Nat→α)
    (order : ∀ i j,edge i j→j<i)
    (closed : ∀ i j,live i→edge i j→live j)
    (step : ∀ i,live i→(∀ j,edge i j→v j=v' j)→v i=v' i) :
    ∀ i,live i→v i=v' i := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi
    apply step i hi
    intro j hj
    exact ih j (order i j hj) (closed i j hi hj)

#print axioms true_two_witnesses
#print axioms actual_sat_and_unsat
#print axioms actual_distinct
#print axioms dependence_iff
#print axioms all_d_independent_iff
#print axioms deletion_iff
#print axioms prune_cone
end R2809
