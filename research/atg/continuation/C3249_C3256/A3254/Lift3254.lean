import Std
namespace A3254
def res (w a b c d : Bool) : Bool := w != ((a && b) != (c && d))
theorem add_res (w u v : Bool) :
    res w true u true v = false ↔ w = (u != v) := by
  cases w <;> cases u <;> cases v <;> decide
theorem mul_res (w u v : Bool) :
    res false true w v u = false ↔ w = (u && v) := by
  cases w <;> cases u <;> cases v <;> decide
theorem eq_res (w u : Bool) :
    res w true u true false = false ↔ w=u := by
  cases w <;> cases u <;> decide
theorem const_res (w u : Bool) :
    res w true u true false = false ↔ w=u := eq_res w u
theorem xor_cancel (a b : Bool) : ((a != b) != b) = a := by
  cases a <;> cases b <;> rfl
theorem bool_guard (x : Bool) : ((x && x) != x)=false := by
  cases x <;> rfl

/-- Source-clause conjunction under forced y=1 makes the single update
residual zero. No claim an arbitrary raw is SAT. -/
theorem final_residual (clauses : List Bool) (h : clauses.all id=true) :
    !(clauses.foldl (· && ·) true)=false := by
  have aux : ∀ (L : List Bool) (b : Bool), L.all id=true →
      L.foldl (· && ·) b = b := by
    intro L
    induction L with
    | nil => intro b h; rfl
    | cons x L ih =>
      intro b h
      have hx : x=true := (List.all_eq_true.mp h) x (by simp)
      have ht : L.all id=true := by
        apply List.all_eq_true.mpr
        intro z hz
        exact (List.all_eq_true.mp h) z (List.mem_cons_of_mem _ hz)
      simp [List.foldl_cons,hx,ih _ ht]
  rw [aux clauses true h]
  rfl

#print axioms add_res
#print axioms mul_res
#print axioms eq_res
#print axioms const_res
#print axioms xor_cancel
#print axioms bool_guard
#print axioms final_residual
end A3254
