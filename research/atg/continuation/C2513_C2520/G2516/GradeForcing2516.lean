import Std
namespace ATG.PA2516

def H (c : Nat) : Nat := 2^(2^c)

theorem H_succ (c : Nat) : H (c+1)=H c*H c := by
  unfold H
  rw [Nat.pow_succ 2 c, Nat.mul_two, Nat.pow_add]

theorem H_mono {a b : Nat} (hab : a≤b) : H a≤H b := by
  unfold H
  exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hab)

/-- A bounded truth signature comparing unique witnesses at two levels
must include every witness through the earlier parameter anchor. -/
theorem forced_threshold (f : Nat→Nat) {a L R : Nat}
    (base : f 0≤L)
    (step : ∀ c, f (c+1)=f c*f c)
    (square : L*L≤R)
    (hom : ∀ c≤a, (f c≤L ↔ f c≤R)) :
    f a≤L := by
  have all : ∀ c≤a, f c≤L := by
    intro c
    induction c with
    | zero => exact fun _ => base
    | succ c ih =>
      intro hc
      have hp := ih (by omega)
      have hn : f (c+1)≤R := by
        rw [step]
        exact Nat.le_trans (Nat.mul_le_mul hp hp) square
      exact (hom (c+1) hc).mpr hn
  exact all a (Nat.le_refl _)

theorem double_jump {a L R : Nat}
    (base : 2≤L) (square : L*L≤R)
    (hom : ∀ c≤a, (H c≤L ↔ H c≤R)) : H a≤L :=
  forced_threshold H base H_succ square hom

def altEval (L R : Nat) : Prop := ∀ c≤L, H c≤R

theorem altEval_iff {L R : Nat} : altEval L R ↔ H L≤R := by
  constructor
  · intro h; exact h L (Nat.le_refl _)
  · intro h c hc; exact Nat.le_trans (H_mono hc) h

/-- Genuine alternating bounded truth comparison forces the final
grade jump once the preceding pair is known to evaluate true. -/
theorem final_jump {A B C : Nat}
    (first : H A≤B) (hom : altEval A B ↔ altEval B C) :
    H B≤C :=
  altEval_iff.mp (hom.mp (altEval_iff.mpr first))

def levels (a : Nat) : Nat→Nat
  | 0 => a
  | k+1 => H (levels a k)

theorem iterate_lower {g : Nat→Nat} {a k : Nat}
    (start : a≤g 0) (jumps : ∀ i<k, H (g i)≤g (i+1)) :
    levels a k≤g k := by
  induction k with
  | zero => exact start
  | succ k ih =>
    have hp := ih (fun i hi => jumps i (by omega))
    exact Nat.le_trans (H_mono hp) (jumps k (by omega))

/-- For three or more grade jumps, depth-one tail comparisons alone
force all but the last jump. One alternating comparison completes it. -/
theorem all_jumps {g : Nat→Nat} {k : Nat} (hk : 3≤k)
    (earlier : ∀ i<k-1, H (g i)≤g (i+1))
    (lastHom : altEval (g (k-2)) (g (k-1)) ↔ altEval (g (k-1)) (g k)) :
    ∀ i<k, H (g i)≤g (i+1) := by
  intro i hi
  by_cases h : i<k-1
  · exact earlier i h
  · have hi' : i=k-1 := by omega
    have h1 := earlier (k-2) (by omega)
    have he : k-2+1=k-1 := by omega
    rw [he] at h1
    have hlast := final_jump h1 lastHom
    have he2 : k-1+1=k := by omega
    simpa [hi',he2] using hlast

theorem exact_grade_lower {g : Nat→Nat} {a k : Nat} (hk : 3≤k)
    (start : a≤g 0)
    (earlier : ∀ i<k-1, H (g i)≤g (i+1))
    (lastHom : altEval (g (k-2)) (g (k-1)) ↔ altEval (g (k-1)) (g k)) :
    levels a k≤g k :=
  iterate_lower start (all_jumps hk earlier lastHom)

theorem H_ge_square {a : Nat} (ha : 2≤a) : (a+2)*(a+2)≤H a := by
  induction a with
  | zero => omega
  | succ a ih =>
    by_cases h : 2≤a
    · have hi := ih h
      have hs : a+3≤(a+2)*(a+2) := by
        have ht := Nat.mul_le_mul_left (a+2) (show 2≤a+2 by omega)
        omega
      rw [H_succ]
      exact Nat.le_trans (Nat.mul_le_mul hs hs) (Nat.mul_le_mul hi hi)
    · have he : a=1 := by omega
      subst a
      decide

theorem H_ge_self {a : Nat} (ha : 2≤a) : a≤H a := by
  have hi := H_ge_square ha
  have hm := Nat.mul_le_mul_left (a+2) (show 1≤a+2 by omega)
  omega

theorem levels_ge2 {a : Nat} (ha : 2≤a) (i : Nat) : 2≤levels a i := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    exact Nat.le_trans ih (H_ge_self ih)

theorem levels_mono {a i j : Nat} (ha : 2≤a) (hij : i≤j) :
    levels a i≤levels a j := by
  induction j with
  | zero =>
    have he : i=0 := by omega
    simp [he]
  | succ j ih =>
    by_cases he : i=j+1
    · simp [he]
    · exact Nat.le_trans (ih (by omega)) (H_ge_self (levels_ge2 ha j))

theorem levels_growth {a : Nat} (ha : 2≤a) (i : Nat) :
    (levels a i+2)*(levels a i+2)≤levels a (i+1) :=
  H_ge_square (levels_ge2 ha i)

theorem chosen_tail_true {a i j c : Nat} (ha : 2≤a) (hij : i<j)
    (hc : c≤levels a i) : H c≤levels a j :=
  Nat.le_trans (H_mono hc) (levels_mono ha (by omega : i+1≤j))

theorem chosen_alt_true {a i j : Nat} (ha : 2≤a) (hij : i<j) :
    altEval (levels a i) (levels a j) :=
  fun c hc => chosen_tail_true ha hij hc

#print axioms H_ge_square
#print axioms H_ge_self
#print axioms levels_ge2
#print axioms levels_mono
#print axioms levels_growth
#print axioms chosen_tail_true
#print axioms chosen_alt_true
#print axioms H_succ
#print axioms H_mono
#print axioms forced_threshold
#print axioms double_jump
#print axioms altEval_iff
#print axioms final_jump
#print axioms iterate_lower
#print axioms all_jumps
#print axioms exact_grade_lower
end ATG.PA2516
