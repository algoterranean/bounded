import Std

namespace ATG.SortedCongruence

/-- A record comparison acts on the entire record, never just the key:
payload and any local provenance fields travel together. -/
def insertBy {R : Type} (key : R→Nat) (a : R) : List R→List R
  | [] => [a]
  | b::rest => if key a≤key b then a::b::rest else b::insertBy key a rest

def sortBy {R : Type} (key : R→Nat) : List R→List R
  | [] => []
  | a::rest => insertBy key a (sortBy key rest)

theorem insert_perm {R : Type} (key : R→Nat) (a : R) (xs : List R) :
    (insertBy key a xs).Perm (a::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons b xs ih =>
    by_cases h : key a≤key b
    · rw [insertBy,if_pos h]
    · rw [insertBy,if_neg h]
      exact (List.Perm.cons b ih).trans (List.Perm.swap a b xs)

theorem sort_perm {R : Type} (key : R→Nat) (xs : List R) :
    (sortBy key xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons a xs ih =>
    exact (insert_perm key a (sortBy key xs)).trans (List.Perm.cons a ih)

/-- Exact permutation of any projected field; in particular a record
origin or payload is not lost or reassigned by the concrete sort. -/
theorem sort_preserves_projection {R A : Type} (key : R→Nat) (project : R→A)
    (xs : List R) : ((sortBy key xs).map project).Perm (xs.map project) :=
  (sort_perm key xs).map project

def sorted {R : Type} (key : R→Nat) (xs : List R) : Prop :=
  xs.Pairwise (fun a b => key a≤key b)

theorem insert_sorted {R : Type} (key : R→Nat) (a : R) (xs : List R)
    (hs : sorted key xs) : sorted key (insertBy key a xs) := by
  induction xs with
  | nil => simp [insertBy,sorted]
  | cons b xs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hs
    by_cases h : key a≤key b
    · rw [insertBy,if_pos h]
      apply List.pairwise_cons.mpr
      refine ⟨?_,hs⟩
      intro x hx
      rcases List.mem_cons.mp hx with he|he
      · exact he.symm ▸ h
      · exact Nat.le_trans h (hhead x he)
    · rw [insertBy,if_neg h]
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih htail⟩
      intro x hx
      have hm := (insert_perm key a xs).mem_iff.mp hx
      rcases List.mem_cons.mp hm with he|he
      · have hb : key b≤key a := by omega
        exact he.symm ▸ hb
      · exact hhead x he

theorem sort_sorted {R : Type} (key : R→Nat) (xs : List R) :
    sorted key (sortBy key xs) := by
  induction xs with
  | nil => simp [sortBy,sorted]
  | cons a xs ih => exact insert_sorted key a (sortBy key xs) ih

/-- Only immediately adjacent equal keys are tested. Different-key
neighbors impose no payload equation. -/
def adjacentAgree {R V : Type} (key : R→Nat) (payload : R→V) : List R→Prop
  | [] => True
  | [_] => True
  | a::b::rest =>
    (key a=key b → payload a=payload b) ∧ adjacentAgree key payload (b::rest)

def allAgree {R V : Type} (key : R→Nat) (payload : R→V) (xs : List R) : Prop :=
  ∀ a, a∈xs→∀ b, b∈xs→key a=key b→payload a=payload b

/-- All equal-key neighbors inside a sorted block propagate the
payload to its head. Sortedness prevents a key from disappearing
and then returning with a different payload. -/
theorem head_agrees {R V : Type} (key : R→Nat) (payload : R→V)
    (a : R) (xs : List R)
    (hs : sorted key (a::xs)) (adj : adjacentAgree key payload (a::xs)) :
    ∀ b, b∈xs → key a=key b → payload a=payload b := by
  induction xs generalizing a with
  | nil => intro b hb; simp at hb
  | cons c xs ih =>
    obtain ⟨hhead,htail⟩ := List.pairwise_cons.mp hs
    obtain ⟨hpair,hadj⟩ := adj
    intro b hb he
    rcases List.mem_cons.mp hb with hc|hc
    · subst b
      exact hpair he
    · have hac : key a≤key c := hhead c (by simp)
      have hcb : key c≤key b := (List.pairwise_cons.mp htail).1 b hc
      have hac' : key a=key c := by omega
      have hcb' : key c=key b := by omega
      exact (hpair hac').trans (ih c htail hadj b hc hcb')

/-- Adjacent agreement is sufficient for every same-key pair, on a
sorted record list. No payload monotonicity is needed. -/
theorem adjacent_to_all {R V : Type} (key : R→Nat) (payload : R→V)
    (xs : List R) (hs : sorted key xs) (adj : adjacentAgree key payload xs) :
    allAgree key payload xs := by
  induction xs with
  | nil => intro a ha; simp at ha
  | cons c xs ih =>
    have htail := (List.pairwise_cons.mp hs).2
    have hadj : adjacentAgree key payload xs := by
      cases xs with
      | nil => trivial
      | cons b rest => exact adj.2
    have hhead := head_agrees key payload c xs hs adj
    intro a ha b hb he
    rcases List.mem_cons.mp ha with ha|ha <;> rcases List.mem_cons.mp hb with hb|hb
    · rw [ha,hb]
    · subst a
      exact hhead b hb he
    · subst b
      exact (hhead a ha he.symm).symm
    · exact ih htail hadj a ha b hb he

theorem all_to_adjacent {R V : Type} (key : R→Nat) (payload : R→V)
    (xs : List R) (h : allAgree key payload xs) :
    adjacentAgree key payload xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    cases xs with
    | nil => trivial
    | cons b rest =>
      refine ⟨h a (by simp) b (by simp),?_⟩
      exact ih (fun x hx y hy he =>
        h x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) he)

/-- The sorted adjacent test is equivalent to the original complete
same-key pairwise congruence condition, without requiring pre-sorted
input or distinct records. -/
theorem sort_adjacent_iff {R V : Type} (key : R→Nat) (payload : R→V)
    (xs : List R) :
    adjacentAgree key payload (sortBy key xs) ↔ allAgree key payload xs := by
  have perm := sort_perm key xs
  constructor
  · intro h a ha b hb he
    have hall := adjacent_to_all key payload _ (sort_sorted key xs) h
    exact hall a (perm.mem_iff.mpr ha) b (perm.mem_iff.mpr hb) he
  · intro h
    apply all_to_adjacent
    intro a ha b hb he
    exact h a (perm.mem_iff.mp ha) b (perm.mem_iff.mp hb) he

/-- Actual decidable adjacent check, useful for a finite gate. -/
def adjacentCheck {R V : Type} [DecidableEq V]
    (key : R→Nat) (payload : R→V) : List R→Bool
  | [] => true
  | [_] => true
  | a::b::rest =>
    (if key a=key b then decide (payload a=payload b) else true) &&
      adjacentCheck key payload (b::rest)

theorem adjacentCheck_spec {R V : Type} [DecidableEq V]
    (key : R→Nat) (payload : R→V) (xs : List R) :
    adjacentCheck key payload xs=true ↔ adjacentAgree key payload xs := by
  induction xs with
  | nil => simp [adjacentCheck,adjacentAgree]
  | cons a xs ih =>
    cases xs with
    | nil => simp [adjacentCheck,adjacentAgree]
    | cons b rest =>
      simp only [adjacentCheck,adjacentAgree,Bool.and_eq_true,ih]
      by_cases h : key a=key b
      · simp [h]
      · simp [h]

theorem sort_check_iff {R V : Type} [DecidableEq V]
    (key : R→Nat) (payload : R→V) (xs : List R) :
    adjacentCheck key payload (sortBy key xs)=true ↔ allAgree key payload xs :=
  (adjacentCheck_spec key payload _).trans (sort_adjacent_iff key payload xs)

/-- Application record with original symbol, full ordered argument
class tuple, and result class (or predicate truth). -/
structure Record (Sym Class Payload Origin : Type) where
  symbol : Sym
  args : List Class
  payload : Payload
  origin : Origin

def congruent {Sym Class Payload Origin : Type}
    (records : List (Record Sym Class Payload Origin)) : Prop :=
  ∀ a, a∈records→∀ b, b∈records→
    a.symbol=b.symbol→a.args=b.args→a.payload=b.payload

/-- Actual key encoding must identify exactly equal symbol/argument
tuples, not hash-collide. This is the explicit record encoding
obligation separating sorting from genuine congruence. -/
theorem finite_congruence_check {Sym Class Payload Origin : Type} [DecidableEq Payload]
    (records : List (Record Sym Class Payload Origin))
    (key : Record Sym Class Payload Origin→Nat)
    (faithful : ∀ a, a∈records→∀ b, b∈records→
      (key a=key b ↔ a.symbol=b.symbol ∧ a.args=b.args)) :
    adjacentCheck key Record.payload (sortBy key records)=true ↔ congruent records := by
  rw [sort_check_iff]
  constructor
  · intro h a ha b hb hs hargs
    exact h a ha b hb ((faithful a ha b hb).mpr ⟨hs,hargs⟩)
  · intro h a ha b hb hk
    obtain ⟨hs,hargs⟩ := (faithful a ha b hb).mp hk
    exact h a ha b hb hs hargs

/-- Actual first adjacent bad pair, preserving the original record
objects and their provenance. -/
def badAdjacent {R V : Type} [DecidableEq V] (key : R→Nat) (payload : R→V) :
    List R→Option (R×R)
  | [] => none
  | [_] => none
  | a::b::rest =>
    if key a=key b ∧ payload a≠payload b then some (a,b)
    else badAdjacent key payload (b::rest)

theorem badAdjacent_none {R V : Type} [DecidableEq V]
    (key : R→Nat) (payload : R→V) (xs : List R) :
    badAdjacent key payload xs=none ↔ adjacentAgree key payload xs := by
  induction xs with
  | nil => simp [badAdjacent,adjacentAgree]
  | cons a xs ih =>
    cases xs with
    | nil => simp [badAdjacent,adjacentAgree]
    | cons b rest =>
      by_cases h : key a=key b ∧ payload a≠payload b
      · simp [badAdjacent,adjacentAgree,h,h.1,h.2]
      · rw [badAdjacent,if_neg h,ih]
        constructor
        · intro ht
          refine ⟨?_,ht⟩
          intro hk
          by_cases hp : payload a=payload b
          · exact hp
          · exact False.elim (h ⟨hk,hp⟩)
        · intro ht
          exact ht.2

theorem badAdjacent_some {R V : Type} [DecidableEq V]
    (key : R→Nat) (payload : R→V) (xs : List R) (x y : R)
    (h : badAdjacent key payload xs=some (x,y)) :
    x∈xs ∧ y∈xs ∧ key x=key y ∧ payload x≠payload y := by
  induction xs with
  | nil => simp [badAdjacent] at h
  | cons a xs ih =>
    cases xs with
    | nil => simp [badAdjacent] at h
    | cons b rest =>
      by_cases hb : key a=key b ∧ payload a≠payload b
      · rw [badAdjacent,if_pos hb] at h
        have he := Prod.mk.inj (Option.some.inj h)
        obtain ⟨rfl,rfl⟩ := he
        exact ⟨by simp,by simp,hb.1,hb.2⟩
      · rw [badAdjacent,if_neg hb] at h
        obtain ⟨hx,hy,hk,hp⟩ := ih h
        exact ⟨List.mem_cons_of_mem a hx,List.mem_cons_of_mem a hy,hk,hp⟩

/-- A failed checked sorted table yields an actual original pair of
applications with identical symbol/argument tuple and conflicting
payload. It is not a fabricated collision from the sorting wires. -/
theorem failed_sort_witness {Sym Class Payload Origin : Type} [DecidableEq Payload]
    (records : List (Record Sym Class Payload Origin))
    (key : Record Sym Class Payload Origin→Nat)
    (faithful : ∀ a, a∈records→∀ b, b∈records→
      (key a=key b ↔ a.symbol=b.symbol ∧ a.args=b.args))
    (fails : adjacentCheck key Record.payload (sortBy key records)=false) :
    ∃ a b, badAdjacent key Record.payload (sortBy key records)=some (a,b) ∧
      a∈records ∧ b∈records ∧ a.symbol=b.symbol ∧ a.args=b.args ∧
      a.payload≠b.payload := by
  cases h : badAdjacent key Record.payload (sortBy key records) with
  | none =>
    have had := (badAdjacent_none key Record.payload _).mp h
    have hc := (adjacentCheck_spec key Record.payload _).mpr had
    rw [fails] at hc
    contradiction
  | some pair =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨ha,hb,hk,hp⟩ := badAdjacent_some key Record.payload _ a b h
    have hperm := sort_perm key records
    have ha' := hperm.mem_iff.mp ha
    have hb' := hperm.mem_iff.mp hb
    obtain ⟨hs,hargs⟩ := (faithful a ha' b hb').mp hk
    exact ⟨a,b,rfl,ha',hb',hs,hargs,hp⟩

end ATG.SortedCongruence
#print axioms ATG.SortedCongruence.failed_sort_witness
#print axioms ATG.SortedCongruence.sort_perm
#print axioms ATG.SortedCongruence.sort_sorted
#print axioms ATG.SortedCongruence.sort_check_iff
#print axioms ATG.SortedCongruence.finite_congruence_check
