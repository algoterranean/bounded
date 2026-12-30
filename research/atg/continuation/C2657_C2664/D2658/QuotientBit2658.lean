import Std
namespace D2658

-- Exact quotient bit can be read from the shifted numerator.
theorem shifted_quotient (N D j:Nat) :
    (N/D)/2^j = (N/2^j)/D := by
  rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm D]

theorem quotient_low_bit (x D:Nat) (hd:D%2=1) :
    (x/D)%2 = (x%2 + (x%D)%2)%2 := by
  have h:=Nat.mod_add_div x D
  have he:=congrArg (fun a:Nat=>a%2) h
  change (x%D+D*(x/D))%2 = x%2 at he
  rw [Nat.add_mod,Nat.mul_mod,hd,Nat.one_mul,Nat.mod_mod] at he
  have ha:=Nat.mod_lt (x%D) (by decide:0<2)
  have hb:=Nat.mod_lt (x/D) (by decide:0<2)
  have hc:=Nat.mod_lt x (by decide:0<2)
  omega

theorem shifted_odd_bit (N D j:Nat) (hd:D%2=1) :
    ((N/D)/2^j)%2 = ((N/2^j)%2+(N/2^j%D)%2)%2 := by
  rw [shifted_quotient]
  exact quotient_low_bit _ _ hd

-- Twos-complement normalization deliberately uses signed carry.
-- Once a zero-source gap begins, negative carry stabilizes at -1,
-- positive carry at 0. These equalities are the stable gap steps.
theorem zero_gap_stable (c:Int) (h:c=0 ∨ c = -1) :
    c/2=c ∧ (c%2=0 ∨ c%2=1) := by
  rcases h with rfl|rfl <;> decide

theorem zero_gap_bounded (c:Int) :
    c/2 ≤ c ∨ c/2=c ∨ c≤c/2 := by omega

-- Efficient odd-modulus compiler's final output rule.
theorem odd_subtract_bit (D r e:Nat) (hd:D%2=1) (hr:r<D) (he:e≤1) :
    (e+(r+D-e)%D%2)%2 = if r=0 then e else r%2 := by
  have hD:0<D:=by omega
  rcases Nat.eq_zero_or_pos e with h0|hp
  · subst e
    simp only [Nat.zero_add,Nat.sub_zero,Nat.add_mod_right,Nat.mod_mod]
    rw [Nat.mod_eq_of_lt hr]
    by_cases h:r=0 <;> simp [h]
  · have h1:e=1:=by omega
    subst e
    by_cases h:r=0
    · subst r
      rw [Nat.zero_add,Nat.mod_eq_of_lt (show D-1<D by omega)]
      simp only [if_true]
      omega
    · have hrew:r+D-1=(r-1)+D:=by omega
      rw [hrew,Nat.add_mod_right,Nat.mod_eq_of_lt (show r-1<D by omega),if_neg h]
      omega

#print axioms odd_subtract_bit
#print axioms shifted_quotient
#print axioms quotient_low_bit
#print axioms shifted_odd_bit
#print axioms zero_gap_stable
end D2658
