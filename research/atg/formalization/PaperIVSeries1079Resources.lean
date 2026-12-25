import PaperIVSeries1079Loop

namespace ATG.PaperIVSeries1079
open ATG.PaperIVSeries1078

def pairBound (n : Nat) : Nat := 4*(n+1)^2+10

def capBound (n : Nat) : Nat := 2*(n+1)*pairBound n+1

def RowBound (n : Nat) (r : Row) : Prop :=
  r.p≤r.q ∧ r.q≤pairBound n ∧ r.inner≤capBound n ∧ r.outer≤capBound n

theorem num_lt_den (j : Nat) : ultraNum j < ultraDen j := by
  have hlo := ultraSchedule.approx_le_slope j
  have hu := ultraSchedule.slope_lt_one rfl rfl
  have hq : 0 < (ultraDen j:ℝ) := by exact_mod_cast ultra_den_pos j
  have hf : (ultraNum j:ℝ)/(ultraDen j:ℝ)<1 := lt_of_le_of_lt hlo hu
  have hcast := (div_lt_iff₀ hq).mp hf
  simp only [one_mul] at hcast
  exact_mod_cast hcast

theorem stage_bound (n p q : Nat) (hp : p≤q) (hq : q≤pairBound n) :
    RowBound n (stageRow n p q) := by
  have hc : cap n q ≤ capBound n := by
    unfold cap capBound
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _
  refine ⟨hp,hq,?_ ,?_⟩
  · exact le_trans (capPow_bounded (cap n q) 10 q) hc
  · exact le_trans (capPow_bounded (cap n q) 10 _) hc

theorem failed_next_den_bound (n j : Nat)
    (h : passed n (stageRow n (ultraNum j) (ultraDen j))=false) :
    ultraDen (j+1)≤4*(n+1)^2 := by
  have hfail : ¬ (2*(n+1)*ultraDen j < ultraDen (j+1)) := by
    intro hh
    have hlt : 2*(n+1)*ultraDen j < 10^(10^ultraDen j) := hh
    have ht := (ultraExceeds_exact _ _).mpr hlt
    rw [← stage_pass_exact n (ultraNum j) _,h] at ht
    contradiction
  exact failed_comparison_materialized_bound n _ _ (ultra_den_pos j)
    (ultra_den_quadratic j) (Nat.le_of_not_gt hfail)

/-- Every concrete returned stage row is polynomially bounded as a
numeric function of n, regardless of the size of the next true
unmaterialized denominator. -/
theorem loop_rows_bounded (n fuel j : Nat) (hq : ultraDen j≤pairBound n) :
    ∀ r∈(loop n fuel (ultraNum j) (ultraDen j)).rows, RowBound n r := by
  induction fuel generalizing j with
  | zero =>
    intro r hr
    by_cases hs : passed n (stageRow n (ultraNum j) (ultraDen j))=true
    all_goals
      simp [loop,hs] at hr
      subst r
      exact stage_bound n _ _ (num_lt_den j).le hq
  | succ f ih =>
    intro r hr
    by_cases hs : passed n (stageRow n (ultraNum j) (ultraDen j))=true
    · simp only [loop,hs,if_true,List.mem_singleton] at hr
      subst r
      exact stage_bound n _ _ (num_lt_den j).le hq
    · have hf : passed n (stageRow n (ultraNum j) (ultraDen j))=false := Bool.eq_false_iff.mpr hs
      have hn := stage_failed_schedule n j hf
      simp only [loop,hf,Bool.false_eq_true,if_false,hn.1,hn.2,List.mem_cons] at hr
      rcases hr with he | hr
      · subst r
        exact stage_bound n _ _ (num_lt_den j).le hq
      · apply ih (j+1) _ r hr
        exact le_trans (failed_next_den_bound n j hf) (Nat.le_add_right _ _)

theorem checker_rows_bounded (n : Nat) :
    ∀ r∈(checkerResult n).rows, RowBound n r := by
  apply loop_rows_bounded n _ 0
  change 10≤4*(n+1)^2+10
  omega

/-- Explicit linear-in-binary-length bit ceilings for the materialized
pairs, comparator caps, and both recursively capped decimal answers. -/
theorem pairBound_bits (n : Nat) :
    Nat.size (pairBound n) ≤ 2*Nat.size (n+1)+4 := by
  let b := Nat.size (n+1)
  have h := Nat.lt_size_self (n+1)
  have hb : n+1 < 2^b := h
  have hpow : 2^(2*b+4) = 16*(2^b)^2 := by rw [pow_add,mul_comm 2 b,pow_mul]; norm_num; ring
  apply Nat.size_le.mpr
  change 4*(n+1)^2+10 < 2^(2*b+4)
  rw [hpow]
  have hpos : 0 < 2^b := by positivity
  have h2 : 2≤2^b := by omega
  nlinarith

theorem capBound_bits (n : Nat) :
    Nat.size (capBound n) ≤ 3*Nat.size (n+1)+6 := by
  let b := Nat.size (n+1)
  have hb : n+1 < 2^b := Nat.lt_size_self _
  have hb2 : 2≤2^b := by omega
  have hpow : 2^(3*b+6) = 64*(2^b)^3 := by rw [pow_add,mul_comm 3 b,pow_mul]; norm_num; ring
  have hpair : pairBound n < 16*(2^b)^2 := by
    change 4*(n+1)^2+10 < _
    nlinarith
  have hm : 2*(n+1)*pairBound n < 2*(2^b)*(16*(2^b)^2) := by
    apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : 2*(n+1)≤2*(2^b)))
    exact Nat.mul_lt_mul_of_pos_left hpair (by positivity)
  apply Nat.size_le.mpr
  change 2*(n+1)*pairBound n+1 < 2^(3*b+6)
  rw [hpow]
  nlinarith

/-- Each stage has at most four explicit integers, all with binary length
bounded by 3|n+1|+6. Counts of stage rows are at most |n+1|+2.
This is an actual log resource bound, not an assumed polynomial-time
reference function. -/
theorem checker_log_binary_resources (n : Nat) :
    (checkerResult n).rows.length ≤ Nat.size (n+1)+2 ∧
    ∀ r∈(checkerResult n).rows,
       Nat.size r.p≤3*Nat.size (n+1)+6 ∧
       Nat.size r.q≤3*Nat.size (n+1)+6 ∧
       Nat.size r.inner≤3*Nat.size (n+1)+6 ∧
       Nat.size r.outer≤3*Nat.size (n+1)+6 := by
  refine ⟨checker_log_length n,?_⟩
  intro r hr
  obtain ⟨hp,hq,hi,ho⟩ := checker_rows_bounded n r hr
  have hb := pairBound_bits n
  have hc := capBound_bits n
  exact ⟨le_trans (Nat.size_le_size (le_trans hp hq)) (by omega),
    le_trans (Nat.size_le_size hq) (by omega),
    le_trans (Nat.size_le_size hi) hc,le_trans (Nat.size_le_size ho) hc⟩

end ATG.PaperIVSeries1079
