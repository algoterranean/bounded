import Std
namespace ATG.G2628
abbrev Word := List Bool
/-- C holds universally. D_w has unique witness w and rejects exactly
one public input. Actual CNF realization is given separately. -/
def C (_x _u : Word) : Bool := true
def D (w x z : Word) : Bool := (z==w) && (x != true::w)
def universal (c d : Word→Word→Bool) (x : Word) : Prop :=
  ∀ u z, c x u=true ∧ d x z=false
def existential (c d : Word→Word→Bool) (x u z : Word) : Prop :=
  c x u=false ∧ d x z=true
def reply (c d : Word→Word→Bool) (x u z : Word) : Prop :=
  ¬(c x u=true ∧ d x z=false)
def first (m : Nat) : Word := List.replicate (m+1) false
def second (z : Word) : Word := true::z
theorem first_ne (w : Word) : first w.length≠true::w := by
  simp [first,List.replicate_succ]
theorem teacher_iff (w u z : Word) :
    reply C (D w) (first w.length) u z ↔ z=w := by
  simp [reply,C,D,first_ne]
theorem second_true (w z : Word) (h : z=w) :
    universal C (D w) (second z) := by
  subst z
  simp [universal,C,D,second]
theorem actual_two_round (w : Word) :
    (∃ u z, reply C (D w) (first w.length) u z) ∧
    ∀ u z, reply C (D w) (first w.length) u z → universal C (D w) (second z) := by
  constructor
  · exact ⟨[],w,(teacher_iff w [] w).mpr rfl⟩
  · intro u z h
    exact second_true w z ((teacher_iff w u z).mp h)
theorem no_existential_claim (w x u z : Word) :
    ¬ existential C (D w) x u z := by simp [existential,C]
def projected (R : Word→Word→Word→Prop) (w z : Word) : Prop :=
  ∃ u,R w u z
/-- Even a thin subrelation holding on one legitimate reply per row
is exactly diagonal after projection. -/
theorem thin_diagonal (R : Word→Word→Word→Prop)
    (sound : ∀ w u z,R w u z → reply C (D w) (first w.length) u z)
    (covered : ∀ w,∃ u z,R w u z) (w z : Word) :
    projected R w z ↔ z=w := by
  constructor
  · rintro ⟨u,h⟩
    exact (teacher_iff w u z).mp (sound w u z h)
  · intro h
    subst z
    obtain ⟨u,z,hz⟩:=covered w
    have he: z=w := (teacher_iff w u z).mp (sound w u z hz)
    subst z
    exact ⟨u,hz⟩
/-- Pointwise semantic equivalence after trivial witness-check removal,
yet reply transport can move the common column to row-dependent w. -/
def Dcanonical (w x z : Word) : Bool := (x != true::w) && z.isEmpty
theorem pointwise_equiv (w x : Word) :
    (∃ z,D w x z=true) ↔ ∃ z,Dcanonical w x z=true := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨[],?_⟩
    simp [Dcanonical]
    simp [D] at h
    have hh := h.2
    exact hh
  · rintro ⟨z,h⟩
    refine ⟨w,?_⟩
    simp [D]
    simp [Dcanonical] at h
    exact h.1
theorem canonical_reply (w u z : Word) :
    reply C (Dcanonical w) (first w.length) u z ↔ z=[] := by
  simp [reply,C,Dcanonical,first_ne]
theorem lift_canonical (w u z : Word)
    (h:reply C (Dcanonical w) (first w.length) u z) :
    reply C (D w) (first w.length) u w :=
  (teacher_iff w u w).mpr rfl
#print axioms actual_two_round
#print axioms thin_diagonal
#print axioms pointwise_equiv
#print axioms canonical_reply
end ATG.G2628
