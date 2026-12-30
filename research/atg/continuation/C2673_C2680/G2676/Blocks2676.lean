import Std
namespace ATG.G2676

/-- Every b_j is one bit at stride m in the actual integer multiplier. -/
def spaced (B:Nat) : List Bool→Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+B*spaced B bs

def blocks (B a:Nat) : List Bool→Nat
  | [] => 0
  | b::bs => (if b then a else 0)+B*blocks B a bs

theorem product_blocks (B a:Nat) (bs:List Bool) :
    a*spaced B bs=blocks B a bs := by
  induction bs with
  | nil => simp [spaced,blocks]
  | cons b bs ih =>
    cases b <;> simp [spaced,blocks,Nat.mul_add,Nat.mul_left_comm a B,ih]

theorem blocks_index (B a:Nat) (hB:0<B) (ha:a<B) (bs:List Bool)
    (j:Nat) (hj:j<bs.length):
    ((blocks B a bs)/B^j)%B=(if bs[j] then a else 0) := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [blocks,Nat.pow_zero,Nat.div_one,List.getElem_cons_zero,Nat.add_mul_mod_self_left]
      cases b <;> simp [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hB]
    | succ j =>
      have hj':j<bs.length:=by simpa using hj
      have hdiv: ((if b then a else 0)+B*blocks B a bs)/B=blocks B a bs:=by
        rw [Nat.add_mul_div_left _ _ hB]
        cases b <;> simp [Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hB]
      rw [Nat.pow_succ,Nat.mul_comm (B^j) B,←Nat.div_div_eq_div_mul]
      change ((((if b then a else 0)+B*blocks B a bs)/B)/B^j)%B=_
      rw [hdiv]
      exact ih j hj'

theorem exact_outer_bit (m a:Nat) (ha:a<2^m) (bs:List Bool)
    (i j:Nat) (hi:i<m) (hj:j<bs.length) :
    (a*spaced (2^m) bs).testBit (i+m*j)=(a.testBit i && bs[j]) := by
  rw [product_blocks]
  have he:=blocks_index (2^m) a (Nat.two_pow_pos m) ha bs j hj
  rw [←Nat.pow_mul] at he
  have hb:=congrArg (fun n:Nat=>n.testBit i) he
  change (((blocks (2^m) a bs)/2^(m*j))%2^m).testBit i =
    (if bs[j] then a else 0).testBit i at hb
  rw [Nat.testBit_mod_two_pow] at hb
  simp only [hi,decide_true,Bool.true_and,←Nat.testBit_add] at hb
  rw [hb]
  cases h:bs[j] <;> simp [h]

/-- Finite cardinal ledger for exact coordinate fibers. If each fiber
of an outer-product representation covers at most 2^m input pairs, and
the whole 2^(2m) domain is covered, at least 2^m fibers are required. -/
theorem fiber_count (m F:Nat) (h:2^(m+m)≤F*2^m) : 2^m≤F := by
  rw [Nat.pow_add] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos m)

#print axioms product_blocks
#print axioms blocks_index
#print axioms exact_outer_bit
#print axioms fiber_count
end ATG.G2676
