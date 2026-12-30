import PackedOccurrence
namespace D2610
open D2570

def digits (B p:Nat):Nat→List Nat
  | 0=>[]
  | k+1=>p%B::digits B (p/B) k

theorem digits_pack (B p k:Nat)(hB:0<B)(hp:p < B^k):
  pack B (digits B p k)=p:=by
  induction k generalizing p with
  | zero=>simp [digits,pack] at *;omega
  | succ k ih=>
    have hq:p/B<B^k:=by
      apply (Nat.div_lt_iff_lt_mul hB).mpr
      simpa [Nat.pow_succ] using hp
    rw [digits,pack,ih _ hq,Nat.mod_add_div]

theorem digit_div (B p i:Nat):digit B (p/B) i=digit B p (i+1):=by
  unfold digit
  rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm B]

theorem digits_get (B p k i:Nat)(hi:i < k):
  (digits B p k)[i]?=some (digit B p i):=by
  induction k generalizing p i with
  | zero=>omega
  | succ k ih=>
    cases i with
    | zero=>simp [digits,digit]
    | succ i=>
      rw [digits,List.getElem?_cons_succ,ih _ _ (by omega),digit_div]

theorem digits_length (B p k:Nat):(digits B p k).length=k:=by
  induction k generalizing p with
  | zero=>rfl
  | succ k ih=>simp [digits,ih]

theorem seven_reconstruct (R p:Nat)(hR:0<R)(hp:p < R^7):
  pack R [digit R p 0,digit R p 1,digit R p 2,digit R p 3,
          digit R p 4,digit R p 5,digit R p 6]=p:=by
  have hh:digits R p 7=[digit R p 0,digit R p 1,digit R p 2,digit R p 3,
          digit R p 4,digit R p 5,digit R p 6]:=by
    apply List.ext_getElem?
    intro i
    by_cases ht:i < 7
    · rw [digits_get _ _ _ _ ht]
      have hcases : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6:=by omega
      rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    · have h1:(digits R p 7).length≤i:=by rw [digits_length];omega
      rw [List.getElem?_eq_none_iff.mpr h1,List.getElem?_eq_none_iff.mpr (by simp;omega)]
  rw [←hh,digits_pack _ _ _ hR hp]

#print axioms digits_pack
#print axioms digits_get
#print axioms seven_reconstruct
end D2610
