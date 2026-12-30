import PaperI
namespace A3166
open PaperI

theorem saturated_tail (b t m k : Nat) (hb : 1≤b)
    (sat : capped b t m=t) : capped b t (m+k)=t := by
  induction k with
  | zero=>simpa using sat
  | succ k ih =>
    rw [Nat.add_succ,capped,ih]
    exact Nat.min_eq_left (by simpa using Nat.mul_le_mul_right t hb)

theorem saturated_mono (b t m d : Nat) (hb : 1≤b)
    (sat : capped b t m=t) (hm : m≤d) : capped b t d=t := by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le hm
  exact saturated_tail b t m k hb sat

/-- Actual packed old clock feasibility at every larger degree, not a
claim that the original physical word unchanged passes at new degree. -/
theorem actual_reclock {b t m d : Nat} {w : List Bool}
    (hb:1≤b) (ht:1≤t) (hm:m≤d)
    (ok:Native.checkPackedClock b t m w=true) :
    ∃ w',Native.checkPackedClock b t d w'=true := by
  have p := Native.packedClock_sound hb ht ok
  have hs := (capped_clock_iff b t m hb ht).mpr p
  exact Native.packedClock_exists hb ht
    ((capped_clock_iff b t d hb ht).mp (saturated_mono b t m d hb hs hm))

/-- An explicitly supplied old canonical capped row sequence has identical
prefix and completely saturated suffix at every accepted enlarged degree. -/
theorem canonical_row_prefix (b t m d i : Nat) (hm:m≤d)
    (hi:i≤m) :
    ((List.range (d+1)).map (capped b t)).getD i 0 =
      ((List.range (m+1)).map (capped b t)).getD i 0 := by
  have hi1 : i<d+1:=by omega
  have hi2 : i<m+1:=by omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi1,
    List.getElem?_range hi2]

theorem canonical_row_suffix (b t m d i : Nat) (hb:1≤b)
    (sat:capped b t m=t) (hm:m≤i) (hi:i≤d) :
    ((List.range (d+1)).map (capped b t)).getD i 0=t := by
  have hi1:i<d+1:=by omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi1,
    saturated_mono b t m i hb sat hm]

/-- If an exhaustive actual solver has elapsed at most b^C · 2^v
and 2^v ≤ b^(d-C), degree d pays the whole elapsed. No log convention
needed; v may count a fixed constant multiple of genuine variables. -/
theorem width_budget (b t C d v : Nat) (hC:C≤d)
    (elapsed:t≤b^C*2^v) (width:2^v≤b^(d-C)) : t≤b^d := by
  have hh:=Nat.mul_le_mul_left (b^C) width
  rw [←Nat.pow_add,Nat.add_sub_of_le hC] at hh
  exact Nat.le_trans elapsed hh

theorem failed_clock_width (b t C d v : Nat) (hC:C≤d)
    (elapsed:t≤b^C*2^v) (fails:b^d<t) : b^(d-C)<2^v := by
  by_cases hle:2^v≤b^(d-C)
  · have hp:=width_budget b t C d v hC elapsed hle
    omega
  · omega

#print axioms saturated_tail
#print axioms saturated_mono
#print axioms actual_reclock
#print axioms canonical_row_prefix
#print axioms canonical_row_suffix
#print axioms width_budget
#print axioms failed_clock_width
end A3166
