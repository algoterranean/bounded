import BinomialRatio

namespace ATG.BinomialGaps
open ATG.BinomialRatio

/-- Finite sum on 0,...,n-1. -/
def sumRange (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => sumRange f n+f n

theorem sum_congr (f g : Nat→Nat) (n : Nat)
    (h : ∀ i, i<n→f i=g i) : sumRange f n=sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (by omega)),h n (by omega)]

theorem sum_add (f g : Nat→Nat) (n : Nat) :
    sumRange (fun i => f i+g i) n=sumRange f n+sumRange g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange,ih]; omega

theorem sum_mul (f : Nat→Nat) (q n : Nat) :
    sumRange (fun i => q*f i) n=q*sumRange f n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => simp [sumRange,ih,Nat.mul_add]

theorem sum_zero (n : Nat) : sumRange (fun _ => 0) n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [sumRange,ih]

/-- Reindex a sum after removing its zeroth term. -/
theorem sum_shift (f : Nat→Nat) (n : Nat) :
    sumRange f (n+1)=f 0+sumRange (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih =>
    change sumRange f (n+1)+f (n+1) =
      f 0+(sumRange (fun i => f (i+1)) n+f (n+1))
    rw [ih]
    omega

/-- Forget one ordered anchor. A gap of N available colors can place
the anchor after x colors; the left/right subgap capacities are
x and N-1-x. -/
def forgetSum (N a b : Nat) : Nat :=
  sumRange (fun x => choose x a*choose (N-1-x) b) N

theorem forget_zero_right (N a : Nat) :
    forgetSum (N+1) a 0 = forgetSum N a 0+choose N a := by
  unfold forgetSum
  simp only [sumRange,choose_zero,Nat.mul_one]

theorem forget_succ_right (N a b : Nat) :
    forgetSum (N+1) a (b+1)=forgetSum N a b+forgetSum N a (b+1) := by
  unfold forgetSum
  rw [sumRange]
  have hlast : N+1-1-N=0 := by omega
  rw [hlast]
  simp only [choose,Nat.mul_zero,Nat.add_zero]
  have hh := sum_congr
    (fun x => choose x a*choose (N+1-1-x) (b+1))
    (fun x => choose x a*choose (N-1-x) b+
      choose x a*choose (N-1-x) (b+1)) N
    (fun x hx => by
      have h : N+1-1-x=(N-1-x)+1 := by omega
      change choose x a*choose (N+1-1-x) (b+1) =
        choose x a*choose (N-1-x) b+choose x a*choose (N-1-x) (b+1)
      rw [h,choose,Nat.mul_add])
  rw [hh,sum_add]

/-- Exact ordered-gap forget identity, including empty gaps. This is
the ordinary binomial basis rule used in PI206's numerical color-gap
counting, not an assumed factor-count equality. -/
theorem forget_anchor (N a b : Nat) :
    forgetSum N a b=choose N (a+b+1) := by
  induction N generalizing a b with
  | zero => simp [forgetSum,sumRange,choose]
  | succ N ih =>
    cases b with
    | zero =>
      rw [forget_zero_right,ih]
      simp only [Nat.add_zero]
      rw [choose]
      omega
    | succ b =>
      rw [forget_succ_right,ih a b,ih a (b+1)]
      have he : a+(b+1)+1=(a+b+1)+1 := by omega
      rw [he,choose]

/-- Ordinary binomial convolution for splitting a gap into parts of
sizes A and B, without a distinguished middle anchor. -/
def convolution (A B k : Nat) : Nat :=
  sumRange (fun i => choose A i*choose B (k-i)) (k+1)

theorem convolution_zero (B k : Nat) : convolution 0 B k=choose B k := by
  unfold convolution
  rw [sum_shift]
  have hz := sum_congr
    (fun i => choose 0 (i+1)*choose B (k-(i+1))) (fun _ => 0) k
    (fun i _ => by simp [choose])
  rw [hz,sum_zero]
  simp [choose]

theorem convolution_kzero (A B : Nat) : convolution A B 0=1 := by
  simp [convolution,sumRange,choose_zero]

/-- Pascal recurrence in the first block of the convolution. -/
theorem convolution_succ (A B k : Nat) :
    convolution (A+1) B (k+1)=convolution A B k+convolution A B (k+1) := by
  unfold convolution
  rw [sum_shift,sum_shift (fun i => choose A i*choose B (k+1-i))]
  simp only [choose_zero,Nat.one_mul,Nat.sub_zero]
  have h := sum_congr
    (fun i => choose (A+1) (i+1)*choose B (k+1-(i+1)))
    (fun i => choose A i*choose B (k-i)+
      choose A (i+1)*choose B (k+1-(i+1))) (k+1)
    (fun i _ => by
      change choose (A+1) (i+1)*choose B (k+1-(i+1)) =
        choose A i*choose B (k-i)+choose A (i+1)*choose B (k+1-(i+1))
      rw [choose,Nat.add_mul]
      have h : k+1-(i+1)=k-i := by omega
      rw [h])
  rw [h,sum_add]
  omega

/-- Vandermonde convolution, proved solely from the Pascal recursion
and exact finite sum recurrence. -/
theorem vandermonde (A B k : Nat) :
    convolution A B k=choose (A+B) k := by
  induction A generalizing k with
  | zero => simpa using convolution_zero B k
  | succ A ih =>
    cases k with
    | zero => rw [convolution_kzero,choose_zero]
    | succ k =>
      rw [convolution_succ,ih k,ih (k+1)]
      have h : A+1+B=A+B+1 := by omega
      rw [h,choose]

/-- Introduce a distinguished middle anchor into an old gap. The
old gap has A+B+1 colors. A selected private color subset of size
k+1 either uses the new anchor or does not. -/
theorem introduce_anchor (A B k : Nat) :
    choose (A+B+1) (k+1)=convolution A B k+convolution A B (k+1) := by
  rw [choose,vandermonde,vandermonde]

/-- On a union of u selected colors, each color is left-only,
right-only or both. This nonnegative coefficient counts the choices
whose left and right cardinalities are a,b, respectively. -/
def unionWays : Nat→Nat→Nat→Nat
  | 0, a, b => if a=0 ∧ b=0 then 1 else 0
  | u+1, 0, 0 => 0
  | u+1, a+1, 0 => unionWays u a 0
  | u+1, 0, b+1 => unionWays u 0 b
  | u+1, a+1, b+1 =>
      unionWays u a (b+1)+unionWays u (a+1) b+unionWays u a b

/-- Generic Pascal transfer for any coefficient sequence. -/
theorem pascal_sum (n : Nat) (f : Nat→Nat) :
    sumRange (fun u => choose (n+1) u*f u) (n+2)=
      sumRange (fun u => choose n u*f u) (n+1)+
      sumRange (fun u => choose n u*f (u+1)) (n+1) := by
  rw [sum_shift]
  simp only [choose_zero,Nat.one_mul]
  have h := sum_congr
    (fun i => choose (n+1) (i+1)*f (i+1))
    (fun i => choose n i*f (i+1)+choose n (i+1)*f (i+1)) (n+1)
    (fun i _ => by
      change choose (n+1) (i+1)*f (i+1) =
        choose n i*f (i+1)+choose n (i+1)*f (i+1)
      rw [choose,Nat.add_mul])
  rw [h,sum_add,sum_shift (fun i => choose n i*f i)]
  simp only [choose_zero,Nat.one_mul]
  have hz : choose n (n+1)=0 := choose_past n (n+1) (by omega)
  have ht : sumRange (fun i => choose n (i+1)*f (i+1)) (n+1)=
      sumRange (fun i => choose n (i+1)*f (i+1)) n := by
    rw [sumRange]
    simp [hz]
  rw [ht]
  omega

def joinSum (n a b : Nat) : Nat :=
  sumRange (fun u => choose n u*unionWays u a b) (n+1)

theorem join_step00 (n : Nat) : joinSum (n+1) 0 0=joinSum n 0 0 := by
  unfold joinSum
  rw [pascal_sum]
  have hz := sum_congr
    (fun u => choose n u*unionWays (u+1) 0 0) (fun _ => 0) (n+1)
    (fun u _ => by simp [unionWays])
  rw [hz,sum_zero,Nat.add_zero]

theorem join_stepL (n a : Nat) :
    joinSum (n+1) (a+1) 0=joinSum n (a+1) 0+joinSum n a 0 := by
  unfold joinSum
  rw [pascal_sum]
  apply congrArg (fun x => sumRange (fun u => choose n u*unionWays u (a+1) 0) (n+1)+x)
  apply sum_congr
  intro i hi
  rfl

theorem join_stepR (n b : Nat) :
    joinSum (n+1) 0 (b+1)=joinSum n 0 (b+1)+joinSum n 0 b := by
  unfold joinSum
  rw [pascal_sum]
  apply congrArg (fun x => sumRange (fun u => choose n u*unionWays u 0 (b+1)) (n+1)+x)
  apply sum_congr
  intro i hi
  rfl

theorem join_stepBoth (n a b : Nat) :
    joinSum (n+1) (a+1) (b+1)=
      joinSum n (a+1) (b+1)+joinSum n a (b+1)+
      joinSum n (a+1) b+joinSum n a b := by
  unfold joinSum
  rw [pascal_sum]
  have h := sum_congr
    (fun u => choose n u*unionWays (u+1) (a+1) (b+1))
    (fun u => choose n u*unionWays u a (b+1)+
      choose n u*unionWays u (a+1) b+choose n u*unionWays u a b) (n+1)
    (fun i _ => by
      change choose n i*unionWays (i+1) (a+1) (b+1)=
        choose n i*unionWays i a (b+1)+choose n i*unionWays i (a+1) b+
        choose n i*unionWays i a b
      simp only [unionWays,Nat.mul_add])
  rw [h,sum_add,sum_add]
  omega

/-- Exact overlapping binomial-basis join: a left a-subset and right
b-subset can share colors. The sum enumerates their union size and
the nonnegative left/right/both coefficient above. No disjointness
of the private colors is assumed. -/
theorem join_overlap (n a b : Nat) :
    choose n a*choose n b=joinSum n a b := by
  induction n generalizing a b with
  | zero =>
    cases a <;> cases b <;> simp [joinSum,sumRange,choose,unionWays]
  | succ n ih =>
    cases a with
    | zero =>
      cases b with
      | zero =>
        rw [join_step00,←ih]
        simp only [choose_zero,Nat.one_mul]
      | succ b =>
        rw [join_stepR,←ih 0 (b+1),←ih 0 b]
        simp only [choose_zero,Nat.one_mul]
        rw [choose]
        omega
    | succ a =>
      cases b with
      | zero =>
        rw [join_stepL,←ih (a+1) 0,←ih a 0]
        simp only [choose_zero,Nat.mul_one]
        rw [choose]
        omega
      | succ b =>
        rw [join_stepBoth,←ih (a+1) (b+1),←ih a (b+1),←ih (a+1) b,←ih a b]
        rw [choose,choose,Nat.add_mul,Nat.mul_add,Nat.mul_add]
        ac_rfl

/-- The union cannot have more colors than the total left and right
counts. This bounds join coefficient support independently of the
numeric gap size n. -/
theorem unionWays_past (u a b : Nat) (h : a+b<u) :
    unionWays u a b=0 := by
  induction u generalizing a b with
  | zero => omega
  | succ u ih =>
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b =>
        rw [unionWays]
        exact ih 0 b (by omega)
    | succ a =>
      cases b with
      | zero =>
        rw [unionWays]
        exact ih a 0 (by omega)
      | succ b =>
        rw [unionWays,ih a (b+1) (by omega),ih (a+1) b (by omega),ih a b (by omega)]

/-- A sum is unaffected by adding only zero coefficients. -/
theorem sum_stable (f : Nat→Nat) (n k : Nat) (hk : k≤n)
    (zero : ∀ i, k≤i→f i=0) : sumRange f n=sumRange f k := by
  induction n with
  | zero =>
    have he : k=0 := by omega
    rw [he]
  | succ n ih =>
    by_cases he : k=n+1
    · rw [he]
    · have hk' : k≤n := by omega
      rw [sumRange,ih hk',zero n hk',Nat.add_zero]

/-- Fixed polynomial join basis support a+b, independent of the gap
size n. Out-of-range binomial terms and union coefficients vanish. -/
theorem join_fixed_support (n a b : Nat) :
    choose n a*choose n b =
      sumRange (fun u => choose n u*unionWays u a b) (a+b+1) := by
  rw [join_overlap]
  unfold joinSum
  by_cases h : n≤a+b
  · symm
    apply sum_stable _ (a+b+1) (n+1) (by omega)
    intro i hi
    rw [choose_past n i (by omega),Nat.zero_mul]
  · apply sum_stable _ (n+1) (a+b+1) (by omega)
    intro i hi
    rw [unionWays_past i a b (by omega),Nat.mul_zero]

end ATG.BinomialGaps
#print axioms ATG.BinomialGaps.join_fixed_support
#print axioms ATG.BinomialGaps.join_overlap
#print axioms ATG.BinomialGaps.forget_anchor
#print axioms ATG.BinomialGaps.vandermonde
#print axioms ATG.BinomialGaps.introduce_anchor
