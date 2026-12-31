import Std
namespace ATG.Carry3289

def lows (xs : List (Nat × Nat)) : Nat := (xs.map Prod.fst).sum
def highs (xs : List (Nat × Nat)) : Nat := (xs.map Prod.snd).sum

theorem carry_mono (xs : List (Nat × Nat))
    (h : ∀ x ∈ xs, x.1 ≤ x.2) : lows xs ≤ highs xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [lows,highs] at *
    omega

theorem carry_strict (xs : List (Nat × Nat))
    (h : ∀ x ∈ xs, x.1 ≤ x.2)
    (hi : ∃ x ∈ xs, x.1 < x.2) : lows xs < highs xs := by
  induction xs with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, y.1 ≤ y.2 := fun y hy => h y (by simp [hy])
    obtain ⟨y, hy, hys⟩ := hi
    rcases List.mem_cons.mp hy with rfl | hy
    · have hh := carry_mono xs ht
      simp [lows,highs] at *
      omega
    · have hh := ih ht ⟨y,hy,hys⟩
      simp [lows,highs] at *
      omega

theorem bounded_revisions (V : Nat → Nat) (r C : Nat)
    (rise : ∀ i, i < r → V i < V (i+1))
    (bound : V r ≤ C) : r ≤ C := by
  have h : ∀ j, j ≤ r → j + V 0 ≤ V j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have b := rise j (by omega)
      omega
  have := h r (Nat.le_refl _)
  omega

theorem base_context_mono (radix s t a b : Nat)
    (h : s ≤ t) (g : a ≤ b) :
    radix*s+a ≤ radix*t+b := by
  exact Nat.add_le_add (Nat.mul_le_mul_left radix h) g

theorem transport_no_lost_positive {S W : Type}
    (Q : S → W → Prop) (s t : S)
    (weaken : ∀ w, Q s w → Q t w) (ws : List W)
    (h : ∀ w ∈ ws, Q s w) : ∀ w ∈ ws, Q t w := by
  intro w hw
  exact weaken w (h w hw)

theorem local_max_truth {T Q W : Type}
    (feasible : T → Prop) (score : T → Nat)
    (No : T → Q → Prop) (Val : Q → W → Prop) (t : T)
    (repair : ∀ q w, No t q → Val q w →
        ∃ v, feasible v ∧ score t < score v)
    (maximal : ¬ ∃ v, feasible v ∧ score t < score v) :
    ∀ q w, No t q → ¬ Val q w := by
  intro q w hq hw
  exact maximal (repair q w hq hw)

/-- Local domination at a first violating packed block; externally no
    variable-length object induction is needed if its index can be scanned. -/
theorem step_dominate {S T : Type} (leS : S → S → Prop)
    (F : S → T → Prop) (score : T → Nat) (next : S → Nat → S)
    (s t : S) (u v : T)
    (h : leS s t)
    (fu : F s u)
    (carry : ∀ w, F s w → ∃ z, F t z ∧ score w ≤ score z)
    (maxv : ∀ z, F t z → score z ≤ score v)
    (nextmono : ∀ a b, leS s t → a ≤ b → leS (next s a) (next t b)) :
    score u ≤ score v ∧ leS (next s (score u)) (next t (score v)) := by
  obtain ⟨z,hz,hw⟩ := carry u fu
  have hh := Nat.le_trans hw (maxv z hz)
  exact ⟨hh,nextmono _ _ h hh⟩

theorem dominated_acceptance {T Y : Type}
    (D : T → T → Prop) (feas : T → Prop) (accept : Y → T → Prop)
    (top : T) (ftop : feas top)
    (greatest : ∀ z, feas z → D z top)
    (monotone : ∀ y u v, D u v → accept y u → accept y v) :
    ∀ y, (∃ z, feas z ∧ accept y z) ↔ accept y top := by
  intro y
  constructor
  · rintro ⟨z,hz,hy⟩
    exact monotone y z top (greatest z hz) hy
  · intro hy
    exact ⟨top,ftop,hy⟩

#print axioms carry_mono
#print axioms carry_strict
#print axioms bounded_revisions
#print axioms base_context_mono
#print axioms transport_no_lost_positive
#print axioms local_max_truth
#print axioms step_dominate
#print axioms dominated_acceptance
end ATG.Carry3289
