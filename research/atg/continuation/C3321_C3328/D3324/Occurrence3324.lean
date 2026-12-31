import Std
namespace ATG.Occurrence3324

/-- Own first-occurrence/default-false evaluator, matching the
documented standard assignment convention; no Cslib import. -/
def lookup : List Nat→List Bool→Nat→Bool
  | n::ns,b::bs,v => if n=v then b else lookup ns bs v
  | _,_,_ => false

theorem mapped_lookup (σ:Nat→Bool)(names:List Nat)(v:Nat)
    (h:v∈names) : lookup names (names.map σ) v=σ v := by
  induction names with
  | nil => simp at h
  | cons n ns ih =>
    simp only [List.map_cons,lookup]
    by_cases e:n=v
    · simp [e]
    · rw [if_neg e]
      apply ih
      cases List.mem_cons.mp h with
      | inl eq => exact False.elim (e eq.symm)
      | inr mem => exact mem

abbrev Lit := Nat × Bool
abbrev CNF := List (List Lit)
def eval (F:CNF)(a:Nat→Bool):Bool :=
  F.all (fun c=>c.any (fun l=>a l.1 == l.2))

theorem clause_agrees (c:List Lit)(a b:Nat→Bool)
    (h:∀ l∈c,a l.1=b l.1):
    c.any (fun l=>a l.1 == l.2)=c.any (fun l=>b l.1 == l.2) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.any_cons]
    rw [h l (by simp),ih (fun u hu=>h u (by simp [hu]))]

theorem eval_agrees (F:CNF)(a b:Nat→Bool)
    (h:∀ c∈F,∀ l∈c,a l.1=b l.1):eval F a=eval F b := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    have hcs:∀ d∈cs,∀ l∈d,a l.1=b l.1 := fun d hd=>h d (by simp [hd])
    have hc:∀ l∈c,a l.1=b l.1 := h c (by simp)
    simp only [eval,List.all_cons] at *
    rw [clause_agrees c a b hc,ih hcs]

theorem cover_eval (F:CNF)(names:List Nat)(σ:Nat→Bool)
    (h:∀ c∈F,∀ l∈c,l.1∈names):
    eval F (lookup names (names.map σ))=eval F σ := by
  apply eval_agrees
  intro c hc l hl
  exact mapped_lookup σ names l.1 (h c hc l hl)

/-- Repacking an arbitrary original occurrence assignment in a dense
covering list retains exact truth even if original tails are missing. -/
theorem dense_repack (F:CNF)(orig dense:List Nat)(w:List Bool)
    (h:∀ c∈F,∀ l∈c,l.1∈dense):
    eval F (lookup dense (dense.map (lookup orig w)))=eval F (lookup orig w) :=
  cover_eval F dense (lookup orig w) h

#print axioms mapped_lookup
#print axioms clause_agrees
#print axioms eval_agrees
#print axioms cover_eval
#print axioms dense_repack
end ATG.Occurrence3324
