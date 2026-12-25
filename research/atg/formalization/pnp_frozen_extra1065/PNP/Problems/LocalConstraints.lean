import PNP.Problems.CNF

/-! Finite local constraints compiled to CNF with fresh selector variables.
A constraint is a disjunction of conjunctions of signed Boolean variables.
The construction preserves the original variables and allocates one selector
per alternative. These are semantic and structural-size results; a machine
that emits the encoding and its runtime are separate obligations. -/
namespace PNP.Problems.LocalConstraints

open CNF

abbrev Term := List Literal
abbrev Constraint := List Term
abbrev System := List Constraint

def Term.eval (σ : Assignment) (t : Term) : Bool := t.all (Literal.eval σ)
def Constraint.eval (σ : Assignment) (c : Constraint) : Bool := c.any (Term.eval σ)
def System.eval (σ : Assignment) (s : System) : Bool := s.all (Constraint.eval σ)

def Constraint.Bounded (m : Nat) (c : Constraint) : Prop :=
  ∀ t ∈ c, CNF.Clause.Bounded m t

def System.Bounded (m : Nat) (s : System) : Prop :=
  ∀ c ∈ s, c.Bounded m

def selectors (base : Nat) : Constraint → Clause
  | [] => []
  | _ :: rest => ⟨base, true⟩ :: selectors (base + 1) rest

def guards (base : Nat) : Constraint → Formula
  | [] => []
  | t :: rest => t.map (fun l => [⟨base, false⟩, l]) ++ guards (base + 1) rest

def encode (base : Nat) (c : Constraint) : Formula := [selectors base c] ++ guards base c

/-- Select every alternative whose literals hold in the original assignment.
Variables outside the allocated selector interval retain their original value. -/
def extend (σ : Assignment) (base : Nat) (c : Constraint) : Assignment := fun j =>
  if j < base then σ j else
    match c[j - base]? with
    | some t => t.eval σ
    | none => σ j

theorem extend_below (σ : Assignment) (base : Nat) (c : Constraint) {j : Nat}
    (h : j < base) : extend σ base c j = σ j := by simp [extend, h]

theorem extend_above (σ : Assignment) (base : Nat) (c : Constraint) {j : Nat}
    (h : base + c.length ≤ j) : extend σ base c j = σ j := by
  simp [extend, show ¬ j < base by omega, List.getElem?_eq_none (by omega : c.length ≤ j - base)]

theorem extend_at (σ : Assignment) (base : Nat) (c : Constraint) (i : Fin c.length) :
    extend σ base c (base + i.val) = (c[i.val]).eval σ := by
  simp [extend, show ¬ base + i.val < base by omega, Nat.add_sub_cancel_left]

theorem selectors_eval (σ : Assignment) (base : Nat) (c : Constraint) :
    (selectors base c).eval σ = true ↔ ∃ i : Fin c.length, σ (base + i.val) = true := by
  induction c generalizing base with
  | nil => simp [selectors, CNF.Clause.eval]
  | cons t c ih =>
      simp only [selectors, CNF.Clause.eval, Literal.eval, Bool.or_eq_true, ih]
      constructor
      · rintro (h | ⟨i, hi⟩)
        · exact ⟨⟨0, by simp⟩, by simpa using h⟩
        · exact ⟨⟨i.val + 1, by simp⟩,
            by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi⟩
      · rintro ⟨⟨i, hi⟩, h⟩
        cases i with
        | zero => exact Or.inl (by simpa using h)
        | succ i =>
            exact Or.inr ⟨⟨i, by simpa using hi⟩,
              by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h⟩

theorem term_guards_eval (σ : Assignment) (base : Nat) (t : Term) :
    CNF.Formula.eval σ (t.map (fun l => [⟨base, false⟩, l])) = true ↔
      (σ base = true → t.eval σ = true) := by
  induction t with
  | nil => simp [CNF.Formula.eval, Term.eval]
  | cons l t ih =>
      simp only [List.map_cons, CNF.Formula.eval, Bool.and_eq_true, ih,
        CNF.Clause.eval, Literal.eval, Bool.or_false, Term.eval, List.all_cons]
      cases σ base <;> simp

theorem guards_eval (σ : Assignment) (base : Nat) (c : Constraint) :
    (guards base c).eval σ = true ↔
      ∀ i : Fin c.length, σ (base + i.val) = true → (c[i.val]).eval σ = true := by
  induction c generalizing base with
  | nil => simp [guards, CNF.Formula.eval]
  | cons t c ih =>
      simp only [guards, CNF.eval_append, Bool.and_eq_true, term_guards_eval, ih]
      constructor
      · rintro ⟨ht, hc⟩ ⟨i, hi⟩ h
        cases i with
        | zero => exact ht (by simpa using h)
        | succ i =>
            exact hc ⟨i, by simpa using hi⟩
              (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h)
      · intro h
        refine ⟨?_, ?_⟩
        · simpa using h ⟨0, by simp⟩
        · intro i hi
          exact h ⟨i.val + 1, by simp⟩
            (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi)

theorem encode_eval (σ : Assignment) (base : Nat) (c : Constraint) :
    (encode base c).eval σ = true ↔
      (∃ i : Fin c.length, σ (base + i.val) = true) ∧
      (∀ i : Fin c.length, σ (base + i.val) = true → (c[i.val]).eval σ = true) := by
  simp only [encode, List.singleton_append, CNF.Formula.eval, Bool.and_eq_true,
    selectors_eval, guards_eval]

theorem sound (σ : Assignment) (base : Nat) (c : Constraint)
    (h : (encode base c).eval σ = true) : c.eval σ = true := by
  obtain ⟨⟨i, hi⟩, hg⟩ := (encode_eval σ base c).mp h
  exact List.any_eq_true.mpr ⟨c[i.val], List.getElem_mem i.isLt, hg i hi⟩

theorem Term.eval_congr {σ τ : Assignment} {m : Nat} {t : Term}
    (ht : CNF.Clause.Bounded m t) (h : ∀ j, j < m → σ j = τ j) :
    t.eval σ = t.eval τ := by
  induction t with
  | nil => rfl
  | cons l t ih =>
      have hl := h l.index (ht l (by simp))
      have hr := ih (fun l hl => ht l (by simp [hl]))
      simp only [Term.eval, List.all_cons, Literal.eval, hl] at hr ⊢
      rw [hr]

theorem Constraint.eval_congr {σ τ : Assignment} {m : Nat} {c : Constraint}
    (hc : c.Bounded m) (h : ∀ j, j < m → σ j = τ j) : c.eval σ = c.eval τ := by
  induction c with
  | nil => rfl
  | cons t c ih =>
      have ht := Term.eval_congr (hc t (by simp)) h
      have hr := ih (fun t ht => hc t (by simp [ht]))
      simp only [Constraint.eval, List.any_cons] at hr ⊢
      rw [ht, hr]

theorem complete (σ : Assignment) (base : Nat) (c : Constraint)
    (hc : c.Bounded base) (h : c.eval σ = true) :
    (encode base c).eval (extend σ base c) = true := by
  apply (encode_eval _ base c).mpr
  constructor
  · obtain ⟨t, ht, hv⟩ := List.any_eq_true.mp h
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ht
    exact ⟨⟨i, hi⟩, (extend_at σ base c ⟨i, hi⟩).trans hv⟩
  · intro i hi
    have he : (c[i.val]).eval (extend σ base c) = (c[i.val]).eval σ :=
      Term.eval_congr (hc _ (List.getElem_mem i.isLt))
        (fun _ hj => extend_below σ base c hj)
    rw [he]
    exact (extend_at σ base c i).symm.trans hi

/-- A fixed original assignment satisfies the constraint exactly when it
extends to a satisfying CNF assignment. Freshness is an explicit bound. -/
theorem extension_iff (σ : Assignment) (base : Nat) (c : Constraint)
    (hc : c.Bounded base) :
    c.eval σ = true ↔ ∃ τ, (∀ j, j < base → τ j = σ j) ∧ (encode base c).eval τ = true := by
  constructor
  · intro h
    exact ⟨extend σ base c, fun _ hj => extend_below σ base c hj, complete σ base c hc h⟩
  · rintro ⟨τ, ht, he⟩
    exact (Constraint.eval_congr hc ht).symm.trans (sound τ base c he)

def alternatives : System → Nat
  | [] => 0
  | c :: rest => c.length + alternatives rest

def compile (base : Nat) : System → Formula
  | [] => []
  | c :: rest => encode base c ++ compile (base + c.length) rest

/-- The compiler allocates disjoint selector intervals for all constraints. -/
theorem compile_sound (σ : Assignment) (base : Nat) (s : System)
    (h : (compile base s).eval σ = true) : s.eval σ = true := by
  induction s generalizing base with
  | nil => rfl
  | cons c s ih =>
      simp only [compile, CNF.eval_append, Bool.and_eq_true] at h
      simp only [System.eval, List.all_cons, Bool.and_eq_true]
      exact ⟨sound σ base c h.1, ih (base + c.length) h.2⟩

theorem Constraint.bounded_mono {a b : Nat} {c : Constraint}
    (hc : c.Bounded a) (hab : a ≤ b) : c.Bounded b := by
  intro t ht l hl
  exact Nat.lt_of_lt_of_le (hc t ht l hl) hab

theorem selectors_bounded (base limit : Nat) (c : Constraint)
    (h : base + c.length ≤ limit) : (selectors base c).Bounded limit := by
  induction c generalizing base with
  | nil => intro l hl; cases hl
  | cons t c ih =>
      intro l hl
      simp only [selectors, List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp only [List.length_cons] at h
        change base < limit
        omega
      · exact ih (base + 1) (by simp only [List.length_cons] at h; omega) l hl

theorem guards_bounded (base limit : Nat) (c : Constraint)
    (hc : c.Bounded limit) (h : base + c.length ≤ limit) :
    (guards base c).Bounded limit := by
  induction c generalizing base with
  | nil => intro d hd; cases hd
  | cons t c ih =>
      intro d hd l hl
      simp only [guards, List.mem_append, List.mem_map] at hd
      rcases hd with ⟨k, hk, rfl⟩ | hd
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl
        · simp only [List.length_cons] at h
          change base < limit
          omega
        · exact hc t (by simp) l hk
      · exact ih (base + 1) (fun t ht => hc t (by simp [ht]))
          (by simp only [List.length_cons] at h; omega) d hd l hl

theorem encode_bounded (base : Nat) (c : Constraint) (hc : c.Bounded base) :
    (encode base c).Bounded (base + c.length) := by
  intro d hd
  simp only [encode, List.singleton_append, List.mem_cons] at hd
  rcases hd with rfl | hd
  · exact selectors_bounded base _ c (Nat.le_refl _)
  · exact guards_bounded base _ c (Constraint.bounded_mono hc (by omega)) (Nat.le_refl _) d hd

theorem System.eval_congr {σ τ : Assignment} {m : Nat} {s : System}
    (hs : s.Bounded m) (h : ∀ j, j < m → σ j = τ j) : s.eval σ = s.eval τ := by
  induction s with
  | nil => rfl
  | cons c s ih =>
      have hc := Constraint.eval_congr (hs c (by simp)) h
      have hr := ih (fun c hc => hs c (by simp [hc]))
      simp only [System.eval, List.all_cons] at hr ⊢
      rw [hc, hr]

theorem compile_complete (σ : Assignment) (base : Nat) (s : System)
    (hs : s.Bounded base) (h : s.eval σ = true) :
    ∃ τ, (∀ j, j < base → τ j = σ j) ∧
      (compile base s).eval τ = true ∧
      (∀ j, base + alternatives s ≤ j → τ j = σ j) := by
  induction s generalizing σ base with
  | nil => exact ⟨σ, fun _ _ => rfl, rfl, fun _ _ => rfl⟩
  | cons c s ih =>
      have hc := hs c (by simp)
      have hr : System.Bounded base s := fun d hd => hs d (by simp [hd])
      simp only [System.eval, List.all_cons, Bool.and_eq_true] at h
      have hce := complete σ base c hc h.1
      have hre : System.eval (extend σ base c) s = true :=
        (System.eval_congr hr (fun _ hj => extend_below σ base c hj)).trans h.2
      obtain ⟨τ, hlow, hrest, hhigh⟩ := ih (extend σ base c) (base + c.length)
        (fun d hd => Constraint.bounded_mono (hr d hd) (by omega)) hre
      refine ⟨τ, ?_, ?_, ?_⟩
      · intro j hj
        exact (hlow j (by omega)).trans (extend_below σ base c hj)
      · simp only [compile, CNF.eval_append, Bool.and_eq_true]
        exact ⟨(CNF.Formula.eval_congr (encode_bounded base c hc) hlow).trans hce, hrest⟩
      · intro j hj
        simp only [alternatives] at hj
        exact (hhigh j (by omega)).trans (extend_above σ base c (by omega))

theorem compile_extension_iff (σ : Assignment) (base : Nat) (s : System)
    (hs : s.Bounded base) :
    s.eval σ = true ↔
      ∃ τ, (∀ j, j < base → τ j = σ j) ∧ (compile base s).eval τ = true := by
  constructor
  · intro h
    obtain ⟨τ, hl, he, _⟩ := compile_complete σ base s hs h
    exact ⟨τ, hl, he⟩
  · rintro ⟨τ, hl, he⟩
    exact (System.eval_congr hs hl).symm.trans (compile_sound τ base s he)

theorem compile_satisfiable_iff (base : Nat) (s : System) (hs : s.Bounded base) :
    CNF.Satisfiable (compile base s) ↔ ∃ σ, s.eval σ = true := by
  constructor
  · rintro ⟨σ, h⟩
    exact ⟨σ, compile_sound σ base s h⟩
  · rintro ⟨σ, h⟩
    obtain ⟨τ, _, he⟩ := (compile_extension_iff σ base s hs).mp h
    exact ⟨τ, he⟩

theorem compile_bounded (base : Nat) (s : System) (hs : s.Bounded base) :
    (compile base s).Bounded (base + alternatives s) := by
  induction s generalizing base with
  | nil => intro d hd; cases hd
  | cons c s ih =>
      intro d hd l hl
      simp only [compile, List.mem_append] at hd
      rcases hd with hd | hd
      · have hb := encode_bounded base c (hs c (by simp)) d hd l hl
        simp only [alternatives]
        omega
      · have hb := ih (base + c.length)
          (fun d hd => Constraint.bounded_mono (hs d (by simp [hd])) (by omega)) d hd l hl
        simpa only [alternatives, Nat.add_assoc] using hb

/-- Number of input literal occurrences, counted with multiplicity. -/
def weight : Constraint → Nat
  | [] => 0
  | t :: rest => t.length + weight rest

def systemWeight : System → Nat
  | [] => 0
  | c :: rest => weight c + systemWeight rest

theorem alternatives_append (s t : System) : alternatives (s ++ t) = alternatives s + alternatives t := by
  induction s with
  | nil => simp [alternatives]
  | cons c s ih => simp [alternatives, ih, Nat.add_assoc]

theorem systemWeight_append (s t : System) : systemWeight (s ++ t) = systemWeight s + systemWeight t := by
  induction s with
  | nil => simp [systemWeight]
  | cons c s ih => simp [systemWeight, ih, Nat.add_assoc]

def occurrences : Formula → Nat
  | [] => 0
  | c :: rest => c.length + occurrences rest

theorem occurrences_append (f g : Formula) :
    occurrences (f ++ g) = occurrences f + occurrences g := by
  induction f with
  | nil => simp [occurrences]
  | cons c f ih => simp [occurrences, ih, Nat.add_assoc]

theorem selectors_length (base : Nat) (c : Constraint) :
    (selectors base c).length = c.length := by
  induction c generalizing base with
  | nil => rfl
  | cons t c ih => simp [selectors, ih]

theorem guards_length (base : Nat) (c : Constraint) :
    (guards base c).length = weight c := by
  induction c generalizing base with
  | nil => rfl
  | cons t c ih => simp [guards, weight, ih]

theorem term_guards_occurrences (base : Nat) (t : Term) :
    occurrences (t.map (fun l => [⟨base, false⟩, l])) = 2 * t.length := by
  induction t with
  | nil => rfl
  | cons l t ih => simp [occurrences, ih, Nat.mul_add, Nat.add_comm]

theorem guards_occurrences (base : Nat) (c : Constraint) :
    occurrences (guards base c) = 2 * weight c := by
  induction c generalizing base with
  | nil => rfl
  | cons t c ih =>
      simp [guards, weight, occurrences_append, term_guards_occurrences, ih, Nat.mul_add]

theorem encode_length (base : Nat) (c : Constraint) :
    (encode base c).length = 1 + weight c := by simp [encode, guards_length, Nat.add_comm]

theorem encode_occurrences (base : Nat) (c : Constraint) :
    occurrences (encode base c) = c.length + 2 * weight c := by
  simp [encode, occurrences, selectors_length, guards_occurrences]

theorem compile_length (base : Nat) (s : System) :
    (compile base s).length = s.length + systemWeight s := by
  induction s generalizing base with
  | nil => rfl
  | cons c s ih =>
      simp only [compile, List.length_append, encode_length, ih, List.length_cons, systemWeight]
      omega

theorem compile_occurrences (base : Nat) (s : System) :
    occurrences (compile base s) = alternatives s + 2 * systemWeight s := by
  induction s generalizing base with
  | nil => rfl
  | cons c s ih =>
      simp only [compile, occurrences_append, encode_occurrences, ih,
        alternatives, systemWeight, Nat.mul_add]
      omega

end PNP.Problems.LocalConstraints
