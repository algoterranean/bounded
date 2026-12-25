import PaperIVSeries1078Standard
import Mathlib.Data.Fintype.Pigeonhole

namespace ATG.PaperIVSeries1078
open ATG.PaperIVSeries1077

noncomputable def floorAt (x : ℝ) (n : Nat) : Nat :=
  ⌊(n:ℝ)*x⌋₊

theorem floorAt_mono (x : ℝ) (hx : 0 ≤ x) : Monotone (floorAt x) := by
  intro a b hab
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hab) hx

theorem floorAt_step (x : ℝ) (hx : 0 ≤ x) (n : Nat) :
    floorAt x (n+1) = floorAt x n + mechanicalWord x n := by
  change floorAt x (n+1) = floorAt x n + (floorAt x (n+1)-floorAt x n)
  exact (Nat.add_sub_of_le (floorAt_mono x hx (by omega))).symm

theorem mechanical_bit (x : ℝ) (hx : 0 ≤ x) (h1 : x ≤ 1) (n : Nat) :
    mechanicalWord x n ≤ 1 := by
  have hf : (floorAt x (n+1)) ≤ floorAt x n + 1 := by
    unfold floorAt
    rw [← Nat.floor_add_one (by positivity : 0 ≤ (n:ℝ)*x)]
    apply Nat.floor_mono
    push_cast
    nlinarith
  change floorAt x (n+1)-floorAt x n ≤ 1
  omega

/-- A periodic block of the lower mechanical word forces exact
arithmetic progression of the underlying floors along repetitions. -/
theorem period_floor_progression (x : ℝ) (hx : 0 ≤ x)
    (t q : Nat) (hper : ∀ n, t≤n → mechanicalWord x (n+q)=mechanicalWord x n) :
    ∀ k, floorAt x (t+k*q) = floorAt x t+k*(floorAt x (t+q)-floorAt x t) := by
  have hInv : ∀ k, floorAt x (t+k+q)+floorAt x t =
      floorAt x (t+k)+floorAt x (t+q) := by
    intro k
    induction k with
    | zero => simp [add_comm]
    | succ k ih =>
        have he : t+(k+1)+q = t+k+q+1 := by omega
        have he' : t+(k+1) = t+k+1 := by omega
        rw [he, he',floorAt_step x hx (t+k+q), floorAt_step x hx (t+k),
          hper (t+k) (by omega)]
        omega
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hinv := hInv (k*q)
      have hle := floorAt_mono x hx (by omega : t ≤ t+q)
      rw [Nat.succ_mul]
      rw [← add_assoc]
      rw [Nat.succ_mul]
      omega

/-- Any eventual period of a mechanical word forces the actual slope
to be a rational ratio of its period sum and length. -/
theorem eventual_period_forces_rational (x : ℝ) (hx : 0 ≤ x)
    (t q : Nat) (hq : 0 < q)
    (hper : ∀ n, t≤n → mechanicalWord x (n+q)=mechanicalWord x n) :
    x = ((floorAt x (t+q)-floorAt x t:Nat):ℝ)/(q:ℝ) := by
  let s := floorAt x (t+q)-floorAt x t
  have hprog := period_floor_progression x hx t q hper
  have hlow0 : (floorAt x t:ℝ) ≤ (t:ℝ)*x := Nat.floor_le (by positivity)
  have hupp0 : (t:ℝ)*x < (floorAt x t:ℝ)+1 := Nat.lt_floor_add_one _
  have hbound : ∀ k : Nat, -1 < (k:ℝ)*((q:ℝ)*x-(s:ℝ)) ∧
      (k:ℝ)*((q:ℝ)*x-(s:ℝ)) < 1 := by
    intro k
    have hlow : (floorAt x (t+k*q):ℝ) ≤ ((t+k*q:Nat):ℝ)*x :=
      Nat.floor_le (by positivity)
    have hupp : ((t+k*q:Nat):ℝ)*x < (floorAt x (t+k*q):ℝ)+1 :=
      Nat.lt_floor_add_one _
    rw [hprog] at hlow hupp
    push_cast at hlow hupp
    change (floorAt x t:ℝ) + (k:ℝ)*(s:ℝ) ≤
      ((t:ℝ)+(k:ℝ)*(q:ℝ))*x at hlow
    change ((t:ℝ)+(k:ℝ)*(q:ℝ))*x <
      (floorAt x t:ℝ) + (k:ℝ)*(s:ℝ)+1 at hupp
    constructor <;> linarith
  have hzero : (q:ℝ)*x-(s:ℝ) = 0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · have hp : 0 < -((q:ℝ)*x-(s:ℝ)) := by linarith
      obtain ⟨k,hk⟩ := exists_nat_gt (1/(-((q:ℝ)*x-(s:ℝ))))
      have hm := (div_lt_iff₀ hp).mp hk
      linarith [(hbound k).1]
    · obtain ⟨k,hk⟩ := exists_nat_gt (1/((q:ℝ)*x-(s:ℝ)))
      have hm := (div_lt_iff₀ hpos).mp hk
      linarith [(hbound k).2]
  have hqF : 0 < (q:ℝ) := by exact_mod_cast hq
  change x = (s:ℝ)/(q:ℝ)
  apply (eq_div_iff hqF.ne').mpr
  linarith [show x*(q:ℝ) = (q:ℝ)*x by ring]

/-- No eventual period in the actual ultra mechanical word. -/
theorem ultra_not_eventually_periodic (t q : Nat) (hq : 0 < q) :
    ¬ (∀ n, t≤n → mechanicalWord ultraSchedule.slope (n+q)=
        mechanicalWord ultraSchedule.slope n) := by
  intro hh
  have h := eventual_period_forces_rational ultraSchedule.slope
    ultraSchedule.slope_pos.le t q hq hh
  exact ultra_slope_ne_rational _ _ hq h

/-- Finite stationary GF₂ matrix outputs are eventually periodic,
using actual row-state equality, not a supplied recurrence. -/
theorem stationary_eventually_periodic {d : Nat}
    (u : Matrix (Fin 1) (Fin d) F₂) (M : Matrix (Fin d) (Fin d) F₂)
    (v : Matrix (Fin d) (Fin 1) F₂) :
    ∃ t q : Nat, 0 < q ∧ ∀ n, t ≤ n → stationary u M v (n+q)=stationary u M v n := by
  classical
  obtain ⟨i,j,hij,heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : Nat => u*M^n)
  have hordered : ∃ i j : Nat, i<j ∧ u*M^i=u*M^j := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i,j,h,heq⟩
    · exact ⟨j,i,h,heq.symm⟩
  obtain ⟨t,j,htj,hrow⟩ := hordered
  let q := j-t
  have hq : 0 < q := by dsimp [q]; omega
  have ht : t+q=j := by dsimp [q]; omega
  refine ⟨t,q,hq,?_⟩
  intro n hn
  let k := n-t
  have hn' : n=t+k := by dsimp [k]; omega
  have h1 : n+q=j+k := by omega
  rw [stationary,stationary,h1,hn',pow_add,pow_add,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,hrow]

/-- Explicit standard no-representation theorem for the actual ultra
mechanical word over GF₂. No cut or bounded-arithmetic assertion. -/
theorem ultra_no_stationary {d : Nat}
    (u : Matrix (Fin 1) (Fin d) F₂) (M : Matrix (Fin d) (Fin d) F₂)
    (v : Matrix (Fin d) (Fin 1) F₂) :
    ¬ (∀ n, stationary u M v n = (mechanicalWord ultraSchedule.slope n:F₂)) := by
  intro h
  obtain ⟨t,q,hq,hper⟩ := stationary_eventually_periodic u M v
  apply ultra_not_eventually_periodic t q hq
  intro n hn
  have hh := hper n hn
  rw [h,h] at hh
  have hb1 := mechanical_bit ultraSchedule.slope ultraSchedule.slope_pos.le
    (ultraSchedule.slope_lt_one rfl rfl).le n
  have hb2 := mechanical_bit ultraSchedule.slope ultraSchedule.slope_pos.le
    (ultraSchedule.slope_lt_one rfl rfl).le (n+q)
  let a := mechanicalWord ultraSchedule.slope (n+q)
  let b := mechanicalWord ultraSchedule.slope n
  change a = b
  change (a:F₂) = (b:F₂) at hh
  have ha : a=0 ∨ a=1 := by dsimp [a]; omega
  have hb : b=0 ∨ b=1 := by dsimp [b]; omega
  rcases ha with ha|ha <;> rcases hb with hb|hb <;>
    rw [ha,hb] at hh ⊢ <;> simp at hh ⊢

end ATG.PaperIVSeries1078
