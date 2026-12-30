import Std
namespace R2841
abbrev Lit := Nat × Bool
abbrev Clause := List Lit
def InSide (side : Nat → Bool) (b : Bool) (c : Clause) : Prop :=
  ∀ l ∈ c, side l.1 = b
def resolve (a b : Clause) (v : Nat) : Clause :=
  (a.filter (· != (v,true))) ++ (b.filter (· != (v,false)))

theorem resolve_side {side : Nat → Bool} {t : Bool} {a b : Clause} {v : Nat}
    (ha : InSide side t a) (hb : InSide side t b) :
    InSide side t (resolve a b v) := by
  intro l hl
  simp only [resolve, List.mem_append, List.mem_filter] at hl
  rcases hl with h|h
  · exact ha l h.1
  · exact hb l h.1

theorem same_side_of_pivot {side : Nat → Bool} {t u : Bool}
    {a b : Clause} {v : Nat} (ha : InSide side t a) (hb : InSide side u b)
    (hp : (v,true) ∈ a) (hn : (v,false) ∈ b) : t = u := by
  exact (ha (v,true) hp).symm.trans (hb (v,false) hn)

-- A derivation tree for literal resolution from two separate CNFs.
inductive Derives (A B : List Clause) : Clause → Prop where
  | left {c : Clause} : c ∈ A → Derives A B c
  | right {c : Clause} : c ∈ B → Derives A B c
  | step {a b : Clause} {v : Nat} :
      Derives A B a → Derives A B b →
      (v,true) ∈ a → (v,false) ∈ b → Derives A B (resolve a b v)

theorem separate_derivation {A B : List Clause} {side : Nat → Bool}
    (hA : ∀ c ∈ A, InSide side false c)
    (hB : ∀ c ∈ B, InSide side true c)
    {c : Clause} (d : Derives A B c) :
    (InSide side false c ∧ Derives A [] c) ∨
    (InSide side true c ∧ Derives [] B c) := by
  induction d with
  | left h => exact Or.inl ⟨hA _ h, .left h⟩
  | right h => exact Or.inr ⟨hB _ h, .right h⟩
  | step da db hp hn iha ihb =>
    rcases iha with ⟨hsa,ha⟩|⟨hsa,ha⟩
    · rcases ihb with ⟨hsb,hb⟩|⟨hsb,hb⟩
      · exact Or.inl ⟨resolve_side hsa hsb,.step ha hb hp hn⟩
      · cases same_side_of_pivot hsa hsb hp hn
    · rcases ihb with ⟨hsb,hb⟩|⟨hsb,hb⟩
      · cases same_side_of_pivot hsa hsb hp hn
      · exact Or.inr ⟨resolve_side hsa hsb,.step ha hb hp hn⟩

theorem separate_refutation {A B : List Clause} {side : Nat → Bool}
    (hA : ∀ c ∈ A, InSide side false c)
    (hB : ∀ c ∈ B, InSide side true c)
    (d : Derives A B []) :
    Derives A [] [] ∨ Derives [] B [] := by
  rcases separate_derivation hA hB d with h|h
  · exact Or.inl h.2
  · exact Or.inr h.2

def Satisfies (w : Nat → Bool) (c : Clause) : Prop :=
  ∃ l ∈ c, w l.1 = l.2

theorem resolve_sound {w : Nat → Bool} {a b : Clause} {v : Nat}
    (ha : Satisfies w a) (hb : Satisfies w b) :
    Satisfies w (resolve a b v) := by
  obtain ⟨la,hla,hta⟩:=ha
  obtain ⟨lb,hlb,htb⟩:=hb
  by_cases h : la=(v,true)
  · have hv : w v=true := by simpa [h] using hta
    refine ⟨lb,?_,htb⟩
    simp only [resolve,List.mem_append,List.mem_filter]
    right
    refine ⟨hlb,?_⟩
    by_cases hh : lb=(v,false)
    · have hv' : w v=false := by simpa [hh] using htb
      simp [hv] at hv'
    · simpa using hh
  · refine ⟨la,?_,hta⟩
    simp only [resolve,List.mem_append,List.mem_filter]
    exact Or.inl ⟨hla,by simpa using h⟩

theorem derivation_sound {A B : List Clause} {w : Nat → Bool} {c : Clause}
    (hA : ∀ d ∈ A, Satisfies w d) (hB : ∀ d ∈ B, Satisfies w d)
    (d : Derives A B c) : Satisfies w c := by
  induction d with
  | left h => exact hA _ h
  | right h => exact hB _ h
  | step _ _ _ _ ih1 ih2 => exact resolve_sound ih1 ih2

theorem empty_unsat {A B : List Clause} {w : Nat → Bool}
    (hA : ∀ d ∈ A, Satisfies w d) (hB : ∀ d ∈ B, Satisfies w d)
    (d : Derives A B []) : False := by
  obtain ⟨l,hl,_⟩:=derivation_sound hA hB d
  simp at hl

-- Branch orientation: the side with a refutation is never the
-- actual valid Boolean bit of the unique satisfying assignment.
theorem bit_from_bad_branch {F : (Nat → Bool) → Prop} {w : Nat → Bool}
    (hw : F w) (j : Nat) (bad : Bool)
    (hbad : ∀ u, F u → u j ≠ bad) : w j = !bad := by
  have h := hbad w hw
  cases bad <;> cases hj:w j <;> simp_all

#print axioms resolve_side
#print axioms same_side_of_pivot
#print axioms separate_derivation
#print axioms separate_refutation
#print axioms resolve_sound
#print axioms derivation_sound
#print axioms empty_unsat
#print axioms bit_from_bad_branch
end R2841
