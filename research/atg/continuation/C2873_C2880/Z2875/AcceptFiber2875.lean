import FiniteSeed2867
namespace Z2875
open ATG.PaperII PaperI.PrefixCNF Z2867

def acceptCNF (n:Nat)(gs:List Gate)(out:Nat):CNF:=
  gateCNF n gs++[[pos out]]

theorem accept_truth (n:Nat)(gs:List Gate)(out:Nat)(a:Nat→Bool):
    CNFSat a (acceptCNF n gs out)↔CNFSat a (gateCNF n gs)∧a out=true:=by
  rw [acceptCNF,cnf_append]
  constructor
  · rintro ⟨h1,h2⟩
    exact ⟨h1,(clause_pos _ _).mp (h2 _ (by simp))⟩
  · rintro ⟨h1,h2⟩
    refine ⟨h1,?_⟩
    intro c hc
    simp at hc
    subst c
    exact (clause_pos _ _).mpr h2

theorem accepted_extension (n:Nat)(gs:List Gate)(out:Nat)(h:WellDAG n gs)
    (s:Fin n→Bool)(ha:evalDAG n (seedVal s) gs out=true):
    CNFSat (evalDAG n (seedVal s) gs) (acceptCNF n gs out) ∧
      (∀j<n,evalDAG n (seedVal s) gs j=seedVal s j):=by
  exact ⟨(accept_truth _ _ _ _).mpr ⟨eval_satisfies _ _ _ h,ha⟩,
    fun j hj=>eval_preserve _ _ _ _ hj⟩

-- Every actual satisfying extension agrees on each allocated wire with
-- the deterministic evaluation of its input seed. Extra infinitely many
-- unused mathematical bits do not affect the counted finite cube.
theorem accept_unique_on_wires (n:Nat)(gs:List Gate)(out:Nat)(h:WellDAG n gs)
    (s:Fin n→Bool)(a:Nat→Bool)
    (ha:CNFSat a (acceptCNF n gs out))
    (hi:∀j<n,a j=seedVal s j):
    ∀j<n+gs.length,a j=evalDAG n (seedVal s) gs j:=by
  have hsat:CNFSat a (gateCNF n gs) := ((accept_truth _ _ _ _).mp ha).1
  have he:=eval_fixed_of_sat n a gs hsat
  intro j hj
  have ha':evalDAG n a gs j=evalDAG n (seedVal s) gs j:=seed_agree n a _ gs h hi j hj
  rwa [he] at ha'

theorem accept_seed_iff (n:Nat)(gs:List Gate)(out:Nat)(h:WellDAG n gs)
    (ho:out<n+gs.length)(s:Fin n→Bool):
    (∃a:Nat→Bool,CNFSat a (acceptCNF n gs out)∧
      (∀j<n,a j=seedVal s j)) ↔ evalDAG n (seedVal s) gs out=true:=by
  constructor
  · rintro ⟨a,ha,hi⟩
    rw [←accept_unique_on_wires _ _ _ h s a ha hi out ho]
    exact ((accept_truth _ _ _ _).mp ha).2
  · intro ha
    exact ⟨_,accepted_extension _ _ _ h s ha⟩

def pairedUnits (t:Nat):CNF:=[[pos t],[neg t]]
theorem contradiction_units (f:CNF)(t:Nat)(a:Nat→Bool):
    ¬CNFSat a (pairedUnits t++f):=by
  intro h
  obtain ⟨hp,hf⟩:=(cnf_append _ _ _).mp h
  have ht:(a t)=true:=(clause_pos _ _).mp (hp _ (by simp [pairedUnits]))
  have hn:(a t)=false:=(clause_neg _ _).mp (hp _ (by simp [pairedUnits]))
  rw [ht] at hn;contradiction

#print axioms accept_truth
#print axioms accepted_extension
#print axioms accept_unique_on_wires
#print axioms accept_seed_iff
#print axioms contradiction_units
end Z2875
