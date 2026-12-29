import Std
namespace ATG.G2196

-- Explicit rational represented by positive denominator.  Integer
-- numerator/denominator equalities check the exact rank-one factors;
-- no logarithm or floating approximation.
def entry (L i j:Nat):Nat×Nat :=
 if j<i then (2^(L*(i-j)-1),1)
 else if i=j then (1,2)
 else (1,2^(L*(j-i)+1))

theorem diag (L i:Nat):entry L i i=(1,2) := by simp[entry]
theorem below_integral (L i j:Nat) (h:j<i):(entry L i j).2=1 := by simp[entry,h]
theorem above_tiny (L i j N:Nat) (h:i<j) (hN:16*N≤2^L):
 (entry L i j).1=1 ∧ 16*N≤(entry L i j).2 := by
 have hj:¬j<i:=by omega
 have he:i≠j:=by omega
 simp only[entry,hj,he,if_false]
 refine ⟨True.intro, Nat.le_trans hN ?_⟩
 apply Nat.pow_le_pow_right (by decide:0<2)
 have hh:1≤j-i:=by omega
 have hmul:=Nat.mul_le_mul_left L hh
 simp at hmul
 omega

theorem denominator_pos (L i j:Nat):0<(entry L i j).2 := by
 unfold entry
 split
 · change 0<1;decide
 · split
   · change 0<2;decide
   · exact Nat.pow_pos (by decide:0<2)

-- Exact rank-one identity A_ij = 2^(Li) / 2^(Lj+1).
theorem factor_identity (L i j:Nat) (hL:0<L):
 (entry L i j).1*2^(L*j+1)=2^(L*i)*(entry L i j).2 := by
 unfold entry
 by_cases h:j<i
 · simp only[h,if_true,Nat.mul_one]
   rw[←Nat.pow_add]
   congr 1
   have hd:0<i-j:=by omega
   have hp:=Nat.mul_pos hL hd
   have ha:L*(i-j)+L*j=L*i:=by rw[←Nat.mul_add];congr 1;omega
   omega
 · by_cases he:i=j
   · subst j
     simp only[h,if_false,if_true,Nat.one_mul]
     rw[Nat.pow_succ]
   · simp only[h,he,if_false,Nat.one_mul]
     rw[←Nat.pow_add]
     congr 1
     have hh:i≤j:=by omega
     have ha:L*i+L*(j-i)=L*j:=by rw[←Nat.mul_add];congr 1;omega
     omega

-- Uniform upper bound by 2^(L*(B−1)) on entries in one block.
theorem numerator_height (L B i j:Nat) (hi:i<B) (hj:j<B):
 (entry L i j).1≤2^(L*(B-1)) := by
 unfold entry
 by_cases h:j<i
 · simp only[h,if_true]
   apply Nat.pow_le_pow_right (by decide:0<2)
   have h0:i-j≤B-1:=by omega
   have hh:=Nat.mul_le_mul_left L h0
   omega
 · by_cases he:i=j <;> simp[h,he] <;> exact Nat.succ_le_of_lt (Nat.pow_pos (by decide:0<2))

def blockEntry (L B i j:Nat):Nat×Nat :=
 if i/B=j/B then entry L (i%B) (j%B) else (0,1)
theorem block_diag (L B i:Nat):blockEntry L B i i=(1,2) := by simp[blockEntry,diag]
theorem block_cross (L B i j:Nat) (h:i/B≠j/B):blockEntry L B i j=(0,1) := by simp[blockEntry,h]
theorem block_height (L B i j:Nat) (hB:0<B):
 (blockEntry L B i j).1≤2^(L*(B-1)) := by
 unfold blockEntry
 split
 · exact numerator_height _ _ _ _ (Nat.mod_lt _ hB) (Nat.mod_lt _ hB)
 · simp

theorem block_below_integral (L B i j:Nat) (h:i/B=j/B) (hl:j%B<i%B):
 (blockEntry L B i j).2=1 := by simp[blockEntry,h,below_integral _ _ _ hl]
theorem block_above_tiny (L B i j N:Nat) (h:i/B=j/B) (hl:i%B<j%B) (hN:16*N≤2^L):
 (blockEntry L B i j).1=1 ∧ 16*N≤(blockEntry L B i j).2 := by simp[blockEntry,h,above_tiny _ _ _ _ hl hN]

-- Stronger determinant consequence from the source:
-- if 4^N≤(2^h *16N)^r and N≤2^ell, then 2N≤r(h+ell+4).
-- This uses the actual source stronger power inequality; no matrix
-- dimension/rank claim is postulated by the lemma itself.
theorem power_rank_bound (N r h ell:Nat) (hn:N≤2^ell)
 (hp:4^N≤(2^h*(16*N))^r):
 2*N≤r*(h+ell+4) := by
 have h0:2^h*(16*N)≤2^(h+ell+4) := by
   have he:2^(h+ell+4)=2^h*(16*2^ell):=by
     simp[Nat.pow_add,Nat.mul_assoc,Nat.mul_comm]
   rw[he]
   exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hn)
 have h1:=Nat.le_trans hp (Nat.pow_le_pow_left h0 r)
 have h2:4^N=2^(2*N):=by rw[Nat.pow_mul]
 rw[h2,←Nat.pow_mul] at h1
 have e:= (Nat.pow_le_pow_iff_right (by decide:1<2)).mp h1
 simpa only[Nat.mul_comm r (h+ell+4)] using e

-- Naive multiplicative repetition adds exponents, and so cannot
-- distinguish (0,1) from (1,0) after renormalizing diagonal to half.
def expIndex (L:Nat) (i j:Nat):Int := (L:Int)*((i:Int)-(j:Int))-1
theorem tensor_collision (L:Nat):
 expIndex L 0 1 + expIndex L 1 0 + 1 = expIndex L 0 0 := by
 unfold expIndex
 simp <;> omega

-- Injective mixed-radix separation restores half-diagonal only by
-- increasing the maximum label (and hence height) to the product.
theorem radix_inj (B i j k l:Nat) (hB:0<B) (hj:j<B) (hl:l<B)
 (he:i*B+j=k*B+l):i=k ∧ j=l := by
 have hm:=congrArg (fun x:Nat=>x%B) he
 have h1:(i*B+j)%B=j:=by simp[Nat.add_mod,Nat.mod_eq_of_lt hj]
 have h2:(k*B+l)%B=l:=by simp[Nat.add_mod,Nat.mod_eq_of_lt hl]
 change (i*B+j)%B=(k*B+l)%B at hm
 rw[h1,h2] at hm
 subst l
 exact ⟨Nat.eq_of_mul_eq_mul_right hB (Nat.add_right_cancel he),rfl⟩
theorem radix_bound (B i j:Nat) (hi:i<B) (hj:j<B):i*B+j<B*B := by
 have hp:=Nat.mul_le_mul_right B (show i+1≤B by omega)
 rw[Nat.add_mul] at hp
 simp only[Nat.one_mul] at hp
 omega
theorem radix_height (L B i j k l:Nat) (hi:i<B) (hj:j<B) (hk:k<B) (hl:l<B):
 (entry L (i*B+j) (k*B+l)).1≤2^(L*(B*B-1)) :=
 numerator_height _ _ _ _ (radix_bound _ _ _ hi hj) (radix_bound _ _ _ hk hl)

#print axioms tensor_collision
#print axioms radix_inj
#print axioms radix_bound
#print axioms radix_height
#print axioms diag
#print axioms below_integral
#print axioms above_tiny
#print axioms denominator_pos
#print axioms factor_identity
#print axioms numerator_height
#print axioms block_diag
#print axioms block_cross
#print axioms block_height
#print axioms block_below_integral
#print axioms block_above_tiny
#print axioms power_rank_bound
end ATG.G2196
