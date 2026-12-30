import Std
namespace ATG.Probes3050

def rank : List Bool → Nat
 | [] => 0
 | b::bs => (if b then 2^bs.length else 0)+rank bs

theorem rank_bound (xs : List Bool) : rank xs<2^xs.length := by
 induction xs with
 | nil => decide
 | cons b bs ih =>
   cases b <;> simp [rank,Nat.pow_succ] <;> omega

theorem terminal_flip (pre left right : List Bool)
 (sameLen : left.length=right.length) :
 rank (pre++false::left)<rank (pre++true::right) := by
 induction pre with
 | nil =>
   simp only [List.nil_append,rank,Bool.false_eq_true,if_false,if_true,Nat.zero_add]
   have h:=rank_bound left
   rw [sameLen] at h
   omega
 | cons b bs ih =>
   simp only [List.cons_append,rank,List.length_append,List.length_cons]
   rw [sameLen]
   exact Nat.add_lt_add_left ih _

-- Prior row answers and chronology use no changed transition.
theorem unchanged_reply (old new : X → Y) (used : List X)
 (same : ∀ x ∈ used, old x=new x) :
 used.map old=used.map new :=
 List.map_congr_left same

theorem reserve_budget (q rounds probes length : Nat)
 (h : (2^(rounds+probes))*(2*probes+length+2*rounds+1)<q)
 (attempts per : Nat)
 (ha : attempts≤2^(rounds+probes))
 (hp : per≤2*probes+length+2*rounds+1) :
 attempts*per<q :=
 Nat.lt_of_le_of_lt (Nat.mul_le_mul ha hp) h

#print axioms rank_bound
#print axioms terminal_flip
#print axioms unchanged_reply
#print axioms reserve_budget
end ATG.Probes3050
