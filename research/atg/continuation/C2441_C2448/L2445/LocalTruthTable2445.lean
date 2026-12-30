import PaperII
import HistoricalCookCNF

/-! Local finite truth-table clauses for a fixed ordinary TM. The local
port count k is an external constant (may depend on the fixed number
of states), not on input size or time. Each port can alias another;
the exact CNF semantics does not require distinct variables. -/
namespace ATG.PaperII.LocalTruthTable2445
open ATG.PaperII
open ATG.PaperII.HistoricalCook2429

def masks : (k : Nat) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k+1 => (masks k).flatMap (fun a => [Fin.cases false a,Fin.cases true a])

theorem masks_complete {k : Nat} (a : Fin k → Bool) : a ∈ masks k := by
  induction k with
  | zero =>
    have h : a = Fin.elim0 := funext (fun j => Fin.elim0 j)
    simp [masks,h]
  | succ k ih =>
    let r := fun j : Fin k => a j.succ
    have hr : r ∈ masks k := ih r
    apply List.mem_flatMap.mpr
    refine ⟨r,hr,?_⟩
    have he : a = Fin.cases (a 0) r := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [he]
    cases h:a 0 <;> simp [h]

private theorem sum_map_two {α : Type} (l : List α) :
    (l.map (fun _=>2 : α→Nat)).sum = 2*l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih,Nat.mul_add,Nat.add_comm]

theorem masks_length (k : Nat) : (masks k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [masks,List.length_flatMap,sum_map_two,ih,Nat.pow_succ,Nat.mul_comm]

def ruleClause {k N : Nat} (out : Fin N) (port : Fin k → Fin N)
    (g : (Fin k → Bool) → Bool) (v : Fin k → Bool) : List Literal :=
  ⟨out.val,g v⟩ :: List.ofFn (fun j => ⟨(port j).val,!(v j)⟩)

def ruleCNF {k N : Nat} (out : Fin N) (port : Fin k → Fin N)
    (g : (Fin k → Bool) → Bool) : CNF :=
  (masks k).map (ruleClause out port g)

theorem ruleClause_exact {k N : Nat} (out : Fin N) (port : Fin k → Fin N)
    (g : (Fin k → Bool) → Bool) (v : Fin k → Bool) (a : Fin N → Bool) :
    (ruleClause out port g v).any (litTrue (List.ofFn a)) = true ↔
    a out = g v ∨ ∃ j : Fin k, a (port j) ≠ v j := by
  simp only [ruleClause,List.any_cons,Bool.or_eq_true]
  have hhead := lowerLit_ofFn a (out,g v)
  change litTrue (List.ofFn a) (lowerLit (out,g v)) = true ↔ a out=g v at hhead
  change (litTrue (List.ofFn a) (lowerLit (out,g v)) = true ∨ _) ↔ _
  rw [hhead]
  apply or_congr Iff.rfl
  constructor
  · intro h
    obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hl
    have he := (lowerLit_ofFn a (port j,!(v j))).mp hv
    refine ⟨j,?_⟩
    change a (port j) = !(v j) at he
    rw [he]
    cases v j <;> decide
  · rintro ⟨j,hj⟩
    have he : a (port j) = !(v j) := by cases h:v j <;> simp_all
    exact List.any_eq_true.mpr ⟨lowerLit (port j,!(v j)),List.mem_ofFn.mpr ⟨j,rfl⟩,
      (lowerLit_ofFn a _).mpr he⟩

/-- Complete truth table relation in the exact historical clause
semantics. Evaluating the local input vector fixes the target bit.
The converse shows every legal output vector satisfies every row,
including inconsistent patterns caused by aliased ports. -/
theorem ruleCNF_exact {k N : Nat} (out : Fin N) (port : Fin k → Fin N)
    (g : (Fin k → Bool) → Bool) (a : Fin N → Bool) :
    (ruleCNF out port g).all (fun c => c.any (litTrue (List.ofFn a))) = true ↔
    a out = g (fun j=>a (port j)) := by
  classical
  rw [List.all_eq_true]
  constructor
  · intro h
    let v := fun j=>a (port j)
    have hm : ruleClause out port g v ∈ ruleCNF out port g :=
      List.mem_map.mpr ⟨v,masks_complete v,rfl⟩
    rcases (ruleClause_exact out port g v a).mp (h _ hm) with he|⟨j,hj⟩
    · exact he
    · exact False.elim (hj rfl)
  · intro h c hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    apply (ruleClause_exact _ _ _ _ _).mpr
    by_cases he : v = (fun j=>a (port j))
    · exact Or.inl (by rw [he]; exact h)
    · apply Or.inr
      apply Classical.byContradiction
      intro hn
      apply he
      funext j
      apply Classical.byContradiction
      intro hj
      exact hn ⟨j,fun hh=>hj hh.symm⟩

theorem ruleCNF_size {k N : Nat} (out : Fin N) (port : Fin k → Fin N)
    (g : (Fin k → Bool) → Bool) :
    (ruleCNF out port g).length=2^k ∧
      ∀ c ∈ ruleCNF out port g,c.length=k+1 := by
  constructor
  · simp [ruleCNF,masks_length]
  · intro c hc
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    simp [ruleClause]

#print axioms masks_complete
#print axioms masks_length
#print axioms ruleClause_exact
#print axioms ruleCNF_exact
#print axioms ruleCNF_size
end ATG.PaperII.LocalTruthTable2445
