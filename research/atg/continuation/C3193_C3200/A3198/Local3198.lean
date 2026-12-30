import Std
namespace A3198
/-- True SAT is the OR of the two children. A claimed YES parent
with two NO children supplies an explicit 3-query error list. -/
theorem local_triple (sat sign : α → Bool) (p l r : α)
    (split : sat p = (sat l || sat r))
    (hp : sign p = true) (hl : sign l = false) (hr : sign r = false) :
    sign p ≠ sat p ∨ sign l ≠ sat l ∨ sign r ≠ sat r := by
  cases h₁ : sat l <;> cases h₂ : sat r <;> simp_all

/-- A sequence of claimed-YES path nodes either reaches a verified
positive leaf, has a locally inconsistent two-child split, or has
a directly false sign at a negative constant leaf. -/
inductive Tree where
  | leaf (value : Bool)
  | node (left right : Tree)
deriving DecidableEq

def truth : Tree → Bool
  | .leaf b => b
  | .node l r => truth l || truth r

def valid : Tree → List Bool → Bool
  | .leaf b, [] => b
  | .node l r, false::xs => valid l xs
  | .node l r, true::xs => valid r xs
  | _, _ => false

def ErrorList (s : Tree → Bool) (L : List Tree) : Prop :=
  ∃ x ∈ L, s x ≠ truth x

def greedy (s : Tree → Bool) : Tree → Sum (List Bool) (List Tree)
  | t@(.leaf b) => if b then .inl [] else .inr [t]
  | t@(.node l r) =>
    if s l then
      match greedy s l with
      | .inl w => .inl (false::w)
      | .inr e => .inr e
    else if s r then
      match greedy s r with
      | .inl w => .inl (true::w)
      | .inr e => .inr e
    else .inr [t,l,r]

theorem greedy_correct (s : Tree → Bool) (t : Tree)
    (h : s t = true) :
    match greedy s t with
    | .inl w => valid t w = true
    | .inr L => L.length ≤ 3 ∧ ErrorList s L := by
  induction t with
  | leaf b =>
    cases b <;> simp_all [greedy,valid,ErrorList,truth]
  | node l r il ir =>
    by_cases hl : s l = true
    · have hh := il hl
      cases he : greedy s l with
      | inl w => simp [he] at hh; simp [greedy,hl,he,valid,hh]
      | inr E => simp [he] at hh; simp [greedy,hl,he,hh]
    · by_cases hr : s r = true
      · have hh := ir hr
        cases he : greedy s r with
        | inl w => simp [he] at hh; simp [greedy,hl,hr,he,valid,hh]
        | inr E => simp [he] at hh; simp [greedy,hl,hr,he,hh]
      · have hlf : s l = false := Bool.eq_false_iff.mpr hl
        have hrf : s r = false := Bool.eq_false_iff.mpr hr
        have H := local_triple truth s (.node l r) l r rfl h hlf hrf
        simp only [greedy,hl,hr]
        constructor
        · simp
        · rcases H with H|H|H
          · exact ⟨.node l r,by simp,H⟩
          · exact ⟨l,by simp,H⟩
          · exact ⟨r,by simp,H⟩

/-- Fixed finite KPT source: if a supplied deterministic teacher
returns either a passing reply or a certified local error, then
universal no-passage implies some stage returns a local error.
No assumption about remaining queries after failure. -/
theorem finite_teacher {α : Type} (pass : Nat → α → Prop)
    (error : α → Prop) (reply : Nat → α) (r : Nat)
    (win : ¬ ∀ i < r, pass i (reply i))
    (teacher : ∀ i < r, pass i (reply i) ∨ error (reply i)) :
    ∃ i < r, error (reply i) := by
  classical
  apply Classical.byContradiction
  intro h
  apply win
  intro i hi
  rcases teacher i hi with hp | he
  · exact hp
  · exact False.elim (h ⟨i,hi,he⟩)

#print axioms local_triple
#print axioms greedy_correct
#print axioms finite_teacher
end A3198
