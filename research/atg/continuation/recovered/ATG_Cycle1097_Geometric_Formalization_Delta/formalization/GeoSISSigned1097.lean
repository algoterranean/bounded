import GeoSISPrime1096

/-! Exact Euclidean-size signed kernel projection from an arbitrary accepted
pure word over a prime. This is standard integer arithmetic, not a claim
of an intrinsic signed-output PV compiler. -/
namespace ATG.GeoSISSigned1097
open ATG.GeoSISLift1095 ATG.GeoSISPrime1096 ATG.GeoSISWord1095

def signedDigit (x y : Bool) : Int := (bit x : Int)-(bit y : Int)

def signedVector (q : Nat) (W : Nat→Nat→Nat) (i : Nat) : Int :=
  signedDigit (xProj q W i) (yProj q W i)

def sumI : Nat→(Nat→Int)→Int
  | 0, _ => 0
  | n+1, f => sumI n f+f n

theorem signedDigit_ternary (x y : Bool) :
    signedDigit x y = -1 ∨ signedDigit x y=0 ∨ signedDigit x y=1 := by
  cases x <;> cases y <;> decide

theorem signedDigit_nonzero {x y : Bool} (h:x≠y) : signedDigit x y≠0 := by
  cases x <;> cases y <;> simp_all [signedDigit,bit]

theorem signedDigit_square_bound (x y:Bool) : (signedDigit x y).natAbs^2≤1 := by
  cases x <;> cases y <;> decide

theorem signed_square_sum_bound (m:Nat)(x y:Nat→Bool) :
    sumN m (fun i=>(signedDigit (x i) (y i)).natAbs^2)≤m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumN]
    have h := signedDigit_square_bound (x m) (y m)
    omega

theorem signed_weighted_exact (m:Nat)(a:Nat→Nat)(x y:Nat→Bool) :
    sumI m (fun i=>(a i:Int)*signedDigit (x i) (y i)) =
      (weighted m a (fun i=>bit (x i)):Int)-(weighted m a (fun i=>bit (y i)):Int) := by
  induction m with
  | zero => simp [sumI,weighted,sumN]
  | succ m ih =>
    rw [sumI,ih]
    simp only [weighted,sumN,Int.natCast_add,Int.natCast_mul,signedDigit]
    ring

theorem signed_kernel_exact (q m:Nat)(a:Nat→Nat)(x y:Nat→Bool)
    (h:weighted m a (fun i=>bit (x i))%q=weighted m a (fun i=>bit (y i))%q):
    sumI m (fun i=>(a i:Int)*signedDigit (x i) (y i))%(q:Int)=0 := by
  rw [signed_weighted_exact,Int.sub_emod]
  have hc := congrArg (fun k:Nat=>(k:Int)) h
  change ((weighted m a (fun i=>bit (x i))%q:Nat):Int)=
    ((weighted m a (fun i=>bit (y i))%q:Nat):Int) at hc
  rw [Int.natCast_mod,Int.natCast_mod] at hc
  rw [hc,sub_self,Int.zero_emod]

theorem pure_word_short_integer_kernel {q n m w:Nat} (hq:3≤q)(hp:Nat.Prime q)
    {A:Nat→Nat→Nat}(h:PurePoint q n m A (readWord q m w)) :
    (∀ i,i<m→signedVector q (readWord q m w) i=-1 ∨
      signedVector q (readWord q m w) i=0 ∨ signedVector q (readWord q m w) i=1) ∧
    (∃ i,i<m ∧ signedVector q (readWord q m w) i≠0) ∧
    (∀ r,r<n→sumI m (fun i=>(A r i:Int)*signedVector q (readWord q m w) i)%(q:Int)=0) ∧
    sumN m (fun i=>(signedVector q (readWord q m w) i).natAbs^2)≤m := by
  obtain ⟨hd,hrows⟩:=pure_word_readback_prime hq hp h
  constructor
  · intro i _
    exact signedDigit_ternary _ _
  constructor
  · obtain ⟨i,hi,hne⟩:=hd
    exact ⟨i,hi,signedDigit_nonzero hne⟩
  constructor
  · intro r hr
    exact signed_kernel_exact _ _ _ _ _ (hrows r hr)
  · exact signed_square_sum_bound _ _ _

#print axioms pure_word_short_integer_kernel
end ATG.GeoSISSigned1097
