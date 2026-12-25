import PaperIVSeries1082WordFormula
namespace ATG.PaperIVSeries1082.Word

theorem value_zero (k : Nat) : value k (fun _=>false)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [value,ih]

def padded (k : Nat) (x : Nat→Bool) (j : Nat) : Bool := if j<k then x j else false
theorem value_padded (k d : Nat) (x : Nat→Bool) : value (k+d) (padded k x)=value k x := by
  induction d with
  | zero => exact value_congr (fun j hj=>if_pos hj)
  | succ d ih => rw [Nat.add_succ,value,ih,padded,if_neg (by omega)]; simp

def shifted (i : Nat) (x : Nat→Bool) (j : Nat) : Bool := if i≤j then x (j-i) else false

theorem value_shifted (k i : Nat) (x : Nat→Bool) :
    value (i+k) (shifted i x)=2^i*value k x := by
  induction k with
  | zero =>
    simp only [Nat.add_zero,value,Nat.mul_zero]
    rw [value_congr (f:=shifted i x) (g:=fun _=>false) (fun j hj=>by simp [shifted,if_neg (by omega : ¬i≤j)])]
    apply value_zero
  | succ k ih =>
    rw [Nat.add_succ,value,ih,shifted,if_pos (by omega),Nat.add_sub_cancel_left,value,pow_add]
    ring

def partialRow (k i : Nat) (x y : Nat→Bool) (j : Nat) : Bool :=
  y i && shifted i (padded k x) j

theorem partial_value (k i : Nat) (x y : Nat→Bool) (hi:i<k) :
    value (2*k) (partialRow k i x y)=2^i*value k x*(y i).toNat := by
  cases he : y i
  · rw [show partialRow k i x y=(fun _=>false) by funext j;simp [partialRow,he],value_zero]
    simp [he]
  · have hp : partialRow k i x y=shifted i (padded k x) := by funext j;simp [partialRow,he]
    rw [hp,show 2*k=i+(k+(k-i)) by omega,value_shifted,value_padded]
    simp [he]

/-- Full-width multiplication by accumulation of literal shifted partial
rows. The carry array for every addition is supplied separately. -/
def MulLocal (k : Nat) (x y : Nat→Bool) (acc c : Nat→Nat→Bool) : Prop :=
  (∀ j<2*k,acc 0 j=false) ∧
  ∀ i<k, c i 0=false ∧ c i (2*k)=false ∧
    AddLocal (2*k) (acc i) (partialRow k i x y) (acc (i+1)) (c i)

theorem mul_acc_value (k : Nat) (x y : Nat→Bool) (acc c : Nat→Nat→Bool)
    (h : MulLocal k x y acc c) (i : Nat) (hi:i≤k) :
    value (2*k) (acc i)=value k x*value i y := by
  induction i with
  | zero =>
    rw [value,value_congr (g:=fun _=>false) h.1,value_zero,Nat.mul_zero]
  | succ i ih =>
    have hh := h.2 i (by omega)
    have ha := addLocal_sound _ _ _ _ _ hh.2.2
    simp [hh.1,hh.2.1] at ha
    rw [ih (by omega),partial_value _ _ _ _ (by omega)] at ha
    rw [value]
    calc
      _ = value k x*value i y+2^i*value k x*(y i).toNat := ha.symm
      _ = _ := by ring

theorem mul_local_sound (k : Nat) (x y : Nat→Bool) (acc c : Nat→Nat→Bool)
    (h : MulLocal k x y acc c) :
    value (2*k) (acc k)=value k x*value k y := mul_acc_value k x y acc c h k le_rfl

theorem value_mono (k i : Nat) (x : Nat→Bool) (hi:i≤k) :
    value i x≤value k x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d with
  | zero => simp
  | succ d ih => rw [Nat.add_succ,value]; omega

theorem mul_prefix_bound (k i : Nat) (x y : Nat→Bool) (hi:i≤k) :
    value k x*value i y<2^(2*k) := by
  have hx := value_bound k x
  have hy : value i y<2^k := (value_mono k i y hi).trans_lt (value_bound k y)
  rw [mul_comm 2 k,pow_mul,pow_two]
  exact Nat.mul_lt_mul_of_lt_of_le hx hy.le (by positivity)

def mulAcc (k : Nat) (x y : Nat→Bool) (i j : Nat) : Bool :=
  (value k x*value i y).testBit j
def mulCarry (k : Nat) (x y : Nat→Bool) (i j : Nat) : Bool :=
  carry (mulAcc k x y i) (partialRow k i x y) j

theorem mul_acc_exact (k i : Nat) (x y : Nat→Bool) (hi:i≤k) :
    value (2*k) (mulAcc k x y i)=value k x*value i y :=
  value_word _ _ (mul_prefix_bound _ _ _ _ hi)

theorem mul_local_complete (k : Nat) (x y : Nat→Bool) :
    MulLocal k x y (mulAcc k x y) (mulCarry k x y) := by
  refine ⟨?_,?_⟩
  · intro j _
    simp [mulAcc,value]
  · intro i hi
    have hsum : value (2*k) (mulAcc k x y i)+value (2*k) (partialRow k i x y)=
        value k x*value (i+1) y := by
      rw [mul_acc_exact _ _ _ _ hi.le,partial_value _ _ _ _ hi,value]
      ring
    have hbound : value (2*k) (mulAcc k x y i)+value (2*k) (partialRow k i x y)<2^(2*k) :=
      hsum ▸ mul_prefix_bound _ _ _ _ (by omega)
    obtain ⟨hc,hval⟩ := add_noncoverflow (2*k) (mulAcc k x y i) (partialRow k i x y) hbound
    have he : value (2*k) (sumBits (mulAcc k x y i) (partialRow k i x y)) =
        value (2*k) (mulAcc k x y (i+1)) := by
      rw [hval,hsum,mul_acc_exact _ _ _ _ (by omega)]
    have hbits := (value_bits_injective _ _ _).mp he
    refine ⟨rfl,hc,?_⟩
    intro j hj
    have hr := addLocal_complete (2*k) (mulAcc k x y i) (partialRow k i x y) j hj
    rw [hbits j hj] at hr
    exact hr

/-- Exact division check reduces to one exact product, one bounded sum,
and a strict comparison of remainder. This mathematical interface handles
the quotient-difference terminal check without unary enumeration. -/
theorem divmod_exact (x y q r : Nat) (hy:0<y) :
    x=q*y+r ∧ r<y ↔ q=x/y ∧ r=x%y := by
  constructor
  · rintro ⟨rfl,hr⟩
    constructor
    · rw [Nat.mul_comm q y,Nat.mul_add_div hy,Nat.div_eq_of_lt hr,Nat.add_zero]
    · rw [Nat.mul_comm q y,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
  · rintro ⟨rfl,rfl⟩
    exact ⟨(Nat.mod_add_div' x y).symm.trans (Nat.add_comm _ _),Nat.mod_lt _ hy⟩

#print axioms value_zero
#print axioms value_padded
#print axioms value_shifted
#print axioms partial_value
#print axioms mul_acc_value
#print axioms mul_local_sound
#print axioms value_mono
#print axioms mul_prefix_bound
#print axioms mul_acc_exact
#print axioms mul_local_complete
#print axioms divmod_exact
end ATG.PaperIVSeries1082.Word
