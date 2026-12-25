import PaperIVSeries1079Resources

/-! Literal per-recursion certificates for capped binary exponentiation.
Every row records the actual halved exponent, child value, capped square,
and returned capped value; local validation does not recompute a huge
power or rely on an oracle. -/
namespace ATG.PaperIVSeries1079

open ATG.PaperIVSeries1078

structure PowRow where
  exponent : Nat
  child : Nat
  square : Nat
  value : Nat
deriving Repr, DecidableEq

structure PowResult where
  value : Nat
  rows : List PowRow
deriving Repr

def powRecord (C b e : Nat) : PowResult :=
  if e=0 then ⟨min C 1,[⟨0,0,0,min C 1⟩]⟩
  else
    let prev := powRecord C b (e/2)
    let x := prev.value
    let y := capMul C x x
    let z := if e%2=0 then y else capMul C y (min C b)
    ⟨z,⟨e,x,y,z⟩::prev.rows⟩
termination_by e
decreasing_by omega

/-- Local row verifier, with each actual child result checked by the
very next record. Zero exponent has a single prescribed row. -/
def ValidPow (C b e v : Nat) : List PowRow → Prop
  | [] => False
  | r::rs =>
    r.exponent=e ∧ r.value=v ∧
    if e=0 then rs=[] ∧ r.child=0 ∧ r.square=0 ∧ v=min C 1
    else r.square=capMul C r.child r.child ∧
      v=(if e%2=0 then r.square else capMul C r.square (min C b)) ∧
      ValidPow C b (e/2) r.child rs

theorem powRecord_value (C b e : Nat) :
    (powRecord C b e).value = capPow C b e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powRecord.eq_1 C b e,capPow.eq_1 C b e]
    by_cases h0 : e=0
    · simp [h0]
    · simp only [h0,if_false,ih (e/2) (by omega)]

theorem powRecord_valid (C b e : Nat) :
    ValidPow C b e (powRecord C b e).value (powRecord C b e).rows := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powRecord.eq_1 C b e]
    by_cases h0 : e=0
    · subst e; simp [ValidPow]
    · simp only [h0,if_false,ValidPow,true_and]
      exact ih (e/2) (by omega)

theorem validPow_sound (C b e v : Nat) (rows : List PowRow)
    (h : ValidPow C b e v rows) : v=capPow C b e := by
  induction rows generalizing e v with
  | nil => exact False.elim h
  | cons r rs ih =>
    simp only [ValidPow] at h
    obtain ⟨he,hv,h⟩ := h
    rw [capPow.eq_1 C b e]
    by_cases h0 : e=0
    · simp only [h0,if_true] at h ⊢
      exact h.2.2.2
    · simp only [h0,if_false] at h ⊢
      obtain ⟨hs,hval,ht⟩ := h
      rw [hval,hs,ih (e/2) r.child ht]

theorem size_halve_lt (e : Nat) (he : 0<e) : Nat.size (e/2)<Nat.size e := by
  have hs : 0<Nat.size e := Nat.size_pos.mpr he
  have hb := Nat.lt_size_self e
  have hpow : 2^Nat.size e=2^(Nat.size e-1)*2 := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1≤Nat.size e)]
    rw [pow_succ]
  rw [hpow] at hb
  have hd : e/2<2^(Nat.size e-1) := by omega
  have hsz : Nat.size (e/2)≤Nat.size e-1 := Nat.size_le.mpr hd
  omega

theorem powRecord_length (C b e : Nat) :
    (powRecord C b e).rows.length≤Nat.size e+1 := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [powRecord.eq_1 C b e]
    by_cases h0 : e=0
    · subst e; simp
    · simp only [h0,if_false,List.length_cons]
      have hlen := ih (e/2) (by omega)
      have hsize := size_halve_lt e (by omega)
      omega

def PowRowBound (C e : Nat) (r : PowRow) : Prop :=
  r.exponent≤e ∧ r.child≤C ∧ r.square≤C ∧ r.value≤C

theorem powRecord_rows_bounded (C b e : Nat) :
    ∀ r∈(powRecord C b e).rows, PowRowBound C e r := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro r hr
    rw [powRecord.eq_1 C b e] at hr
    by_cases h0 : e=0
    · simp [h0] at hr
      subst r
      simp [PowRowBound,min_le_left]
    · simp only [h0,if_false,List.mem_cons] at hr
      obtain heq | hr := hr
      · subst r
        have hc : (powRecord C b (e/2)).value≤C := by
          rw [powRecord_value]; exact capPow_bounded _ _ _
        refine ⟨le_refl e,hc,min_le_left _ _,?_⟩
        split <;> exact min_le_left _ _
      · obtain ⟨ha,hb,hs,hv⟩ := ih (e/2) (by omega) r hr
        exact ⟨le_trans ha (Nat.div_le_self _ _),hb,hs,hv⟩

/-- Raw multiplication operands in each certified recursive row are
both ≤C; even before clipping, each product is ≤C² (so there is no
unaccounted giant intermediate integer). -/
theorem raw_product_bound (C b e : Nat) (r : PowRow)
    (hr : r∈(powRecord C b e).rows) :
    r.child*r.child≤C^2 ∧ r.square*(min C b)≤C^2 := by
  obtain ⟨_,hx,hy,_⟩ := powRecord_rows_bounded C b e r hr
  rw [pow_two]
  exact ⟨Nat.mul_le_mul hx hx,Nat.mul_le_mul hy (min_le_left _ _)⟩

end ATG.PaperIVSeries1079
