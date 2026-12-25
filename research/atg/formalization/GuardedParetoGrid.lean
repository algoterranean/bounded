import GuardedClosedShift
import GuardedCrossedProfile
import PaperIIILiteralPointTheory

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIII ATGPaperIII.Intervals ATG.PaperIIICatalan
noncomputable section

/-- A single infinite rational sequence on the actual Pareto frontier.
    Each finite initial segment supplies the generators of the lattice:
    point i is (1-f(i),f(i)); joining i,j produces the interval hull. -/
def gridRate (i : Nat) : ℝ := rate (i+1) (3*(i+2))
def gridLeft (u : Interval) : ℝ := 1-gridRate u.l
def gridRight (u : Interval) : ℝ := gridRate u.r

theorem gridRate_pos (i : Nat) : 0<gridRate i :=
  rate_pos (by omega) (by omega)
theorem gridRate_third (i : Nat) : gridRate i<1/3 := by
  have hh : gridRate i<rate 1 3 := (rate_lt_iff (show 0<3*(i+2) by omega) (by decide)).mpr (by omega)
  simpa [rate] using hh

theorem gridRate_strict : StrictMono gridRate := by
  intro i j hij
  apply (rate_lt_iff (show 0<3*(i+2) by omega) (show 0<3*(j+2) by omega)).mpr
  nlinarith

theorem gridLeft_pos (u : Interval) : 0<gridLeft u := by
  have := gridRate_third u.l
  unfold gridLeft
  linarith
theorem gridLeft_lt (u : Interval) : gridLeft u<1 := by
  have := gridRate_pos u.l
  unfold gridLeft
  linarith
theorem gridRight_pos (u : Interval) : 0<gridRight u := gridRate_pos _
theorem gridRight_lt (u : Interval) : gridRight u<1 := by
  have := gridRate_third u.r
  unfold gridRight
  linarith

theorem interval_grid_order (u v : Interval) :
    Below u v ↔ gridLeft u≤gridLeft v ∧ gridRight u≤gridRight v := by
  unfold Below gridLeft gridRight
  constructor
  · intro ⟨h1,h2⟩
    exact ⟨sub_le_sub_left (gridRate_strict.monotone h1) _,gridRate_strict.monotone h2⟩
  · intro ⟨h1,h2⟩
    exact ⟨gridRate_strict.le_iff_le.mp (by linarith),gridRate_strict.le_iff_le.mp h2⟩

theorem grid_left_join (u v : Interval) : gridLeft (join u v)=max (gridLeft u) (gridLeft v) := by
  by_cases h : u.l≤v.l
  · have hm : gridLeft v≤gridLeft u := sub_le_sub_left (gridRate_strict.monotone h) _
    rw [max_eq_left hm]
    simp [gridLeft,join,min_eq_left h]
  · have h' : v.l≤u.l := Nat.le_of_not_ge h
    have hm : gridLeft u≤gridLeft v := sub_le_sub_left (gridRate_strict.monotone h') _
    rw [max_eq_right hm]
    simp [gridLeft,join,min_eq_right h']
theorem grid_right_join (u v : Interval) : gridRight (join u v)=max (gridRight u) (gridRight v) := by
  by_cases h : u.r≤v.r
  · have hm : gridRight u≤gridRight v := gridRate_strict.monotone h
    rw [max_eq_right hm]
    simp [gridRight,join,max_eq_right h]
  · have h' : v.r≤u.r := Nat.le_of_not_ge h
    have hm : gridRight v≤gridRight u := gridRate_strict.monotone h'
    rw [max_eq_left hm]
    simp [gridRight,join,max_eq_left h']

theorem closedMixed_axiom_union (p q : Nat) (s t S T b : ℝ) (z : FullFormula) :
    closedTwoPrime p q (max s S) (max t T) b z ↔
    closedTwoPrime p q s t b z ∨ closedTwoPrime p q S T b z := by
  constructor
  · rintro ⟨w,hw,rfl⟩
    rcases hw with hv|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,k,ha,hd,had,hr,rfl⟩|⟨a,d,E,C,ha,hd,had,hr,hcode,rfl⟩
    · exact Or.inl ⟨_,Or.inl hv,rfl⟩
    · rcases lt_max_iff.mp hr with h|h
      · exact Or.inl ⟨_,Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h,rfl⟩),rfl⟩
      · exact Or.inr ⟨_,Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h,rfl⟩),rfl⟩
    · rcases lt_max_iff.mp hr with h|h
      · exact Or.inl ⟨_,Or.inr (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h,rfl⟩)),rfl⟩
      · exact Or.inr ⟨_,Or.inr (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,h,rfl⟩)),rfl⟩
    · exact Or.inl ⟨_,Or.inr (Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,hr,hcode,rfl⟩)),rfl⟩
  · rintro (⟨w,hw,rfl⟩|⟨w,hw,rfl⟩)
    all_goals
      refine ⟨w,?_,rfl⟩
      rcases hw with hv|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,k,ha,hd,had,h,rfl⟩|⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩
      · exact Or.inl hv
      · exact Or.inr (Or.inl ⟨a,d,k,ha,hd,had,lt_max_iff.mpr (by first | exact Or.inl h | exact Or.inr h),rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨a,d,k,ha,hd,had,lt_max_iff.mpr (by first | exact Or.inl h | exact Or.inr h),rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨a,d,E,C,ha,hd,had,h,hcode,rfl⟩))

/-- Actual full-scoped consequences are exactly the shift-stable
    deductive theories used by the earlier finite lattice engine. -/
theorem mixedClosedDeductive (p q : Nat) (s t b : ℝ) :
    ClosedDeductive (closedTwoPrimeConsequences p q s t b) := by
  refine ⟨fun z hz=>(closed_iff_shiftStable z).mp hz.1,?_⟩
  intro z hz hd
  exact ⟨(closed_iff_shiftStable z).mpr hz,derives_replace (fun _ h=>h.2) hd⟩

theorem closedMixed_point_join (p q : Nat) (s t S T b : ℝ) :
    StableJoin (closedTwoPrimeConsequences p q s t b) (closedTwoPrimeConsequences p q S T b) =
      closedTwoPrimeConsequences p q (max s S) (max t T) b := by
  funext z
  apply propext
  constructor
  · rintro ⟨hs,hd⟩
    refine ⟨(closed_iff_shiftStable z).mpr hs,derives_replace ?_ hd⟩
    rintro w (hw|hw)
    · exact derives_mono (fun a ha=>(closedMixed_axiom_union p q s t S T b a).mpr (Or.inl ha)) hw.2
    · exact derives_mono (fun a ha=>(closedMixed_axiom_union p q s t S T b a).mpr (Or.inr ha)) hw.2
  · rintro ⟨hs,hd⟩
    refine ⟨(closed_iff_shiftStable z).mp hs,derives_replace ?_ hd⟩
    intro w hw
    rcases (closedMixed_axiom_union p q s t S T b w).mp hw with h|h
    · exact .axiomOf (Or.inl ⟨closedSeed_axioms_closed _ _ h,.axiomOf h⟩)
    · exact .axiomOf (Or.inr ⟨closedSeed_axioms_closed _ _ h,.axiomOf h⟩)

def gridTheory (p q : Nat) (u : Interval) : Theory :=
  closedTwoPrimeConsequences p q (gridLeft u) (gridRight u) 0

theorem gridTheory_join (p q : Nat) (u v : Interval) :
    StableJoin (gridTheory p q u) (gridTheory p q v)=gridTheory p q (join u v) := by
  unfold gridTheory
  rw [closedMixed_point_join,grid_left_join,grid_right_join]

theorem gridTheory_mono (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {u v : Interval} (h : Below u v) : Incl (gridTheory p q u) (gridTheory p q v) := by
  exact (closedTwoPrime_order p q hpq (gridLeft_pos u) (gridRight_pos u) (gridLeft_pos v) (gridRight_pos v)
    (gridLeft_lt u).le (gridRight_lt u).le (gridLeft_lt v).le (gridRight_lt v).le
    (gridLeft_pos u).le (gridRight_pos u).le (gridLeft_pos v).le (gridRight_pos v).le).mpr
      ((interval_grid_order u v).mp h)

#print axioms gridRate_pos
#print axioms gridRate_third
#print axioms gridRate_strict
#print axioms interval_grid_order
#print axioms grid_left_join
#print axioms grid_right_join
#print axioms closedMixed_axiom_union
#print axioms mixedClosedDeductive
#print axioms closedMixed_point_join
#print axioms gridTheory_join
#print axioms gridTheory_mono
end
end ATG.GuardedResourcePrograms
