import PaperIVUnaryParamChoice1090
namespace ATG.PaperIVUnaryPreparedPair1090
open ATG.PaperIVUnaryPrime1090 ATG.PaperIVUnaryModArith1090
open ATG.PaperIVUnaryPair1090 ATG.PaperIVTwoPart1090 ATG.PaperIVUnaryParamChoice1090
open ATG.PaperIVUnaryFieldSearch1090 ATG.PaperIVPrimeConstruct1081 ATG.PaperIVSmallRemainder1088

/-- Construct p²-1 as actual small unary buffers, then obtain its
largest two-primary divisor by repeated physical-list halving. -/
def preparedExponent (p : List Unit) : ResidueRun :=
  let q := (times p p).tail
  let e := twoPart q q
  ⟨e.value,e.ticks+4*(p.length+1)^2+1⟩

theorem exponent_prepared_exact (p : List Unit) (hp : 1<p.length) :
    (preparedExponent p).value.length=2^twoExponent p.length ∧
    (preparedExponent p).value.length≤p.length^2-1 ∧
    (preparedExponent p).ticks≤(p.length^2+1)*(8*(p.length^2+1)+1)+4*(p.length+1)^2+1 := by
  let q := (times p p).tail
  have hq : q.length=p.length^2-1 := by simp [q,times_length,pow_two]
  have hpos : 0<q.length := by
    rw [hq]
    have hh := Nat.pow_le_pow_left (show 2≤p.length by omega) 2
    norm_num at hh
    omega
  obtain ⟨he,hl,ht⟩ := twoPart_exact q q hpos le_rfl
  have hden : q.length≤p.length^2 := by rw [hq]; omega
  have hm := Nat.mul_le_mul (show q.length+1≤p.length^2+1 by omega)
    (show 8*(q.length+1)+1≤8*(p.length^2+1)+1 by omega)
  refine ⟨?_,?_,?_⟩
  · change (twoPart q q).value.length=_
    rw [he,hq]; rfl
  · change (twoPart q q).value.length≤_
    rwa [hq] at hl
  · change (twoPart q q).ticks+4*(p.length+1)^2+1≤_
    exact Nat.add_le_add_right (Nat.add_le_add_right (ht.trans hm) _) _

/-- Actual pair selection on the bounded exponent generated above,
with a polynomial arithmetic-stage cost in the numeric prime.
The nonsquare b is the output of separately verified uChooseBase. -/
theorem prepared_pair (p b : List Unit) (hp : p.length.Prime) (hp2 : p.length≠2)
    (hb : b.length<p.length) :
    let e := (preparedExponent p).value
    let r := uChoosePair p b e
    r.result.map (interpret p)=choosePair (b.length:ZMod p.length) ∧
    r.ticks≤p.length*p.length*(orderCost p.length (p.length^2)+1)+1+14*(p.length+1)^3 := by
  obtain ⟨he,hs,_⟩ := exponent_prepared_exact p hp.one_lt
  have hc := (exponent_properties p.length hp hp2).2.2.2.1
  obtain ⟨hr,ht⟩ := uChoosePair_exact p b (preparedExponent p).value hp.one_lt hb hc he
  refine ⟨hr,ht.trans ?_⟩
  have h1 : (preparedExponent p).value.length≤p.length^2 := hs.trans (Nat.sub_le _ _)
  have h2 := Nat.mul_le_mul_right (pairCost p.length+1) (show 2*(preparedExponent p).value.length≤2*p.length^2 by omega)
  have hcost : orderCost p.length (preparedExponent p).value.length≤orderCost p.length (p.length^2) := by
    unfold orderCost; omega
  have hm := Nat.mul_le_mul_left (p.length*p.length) (Nat.add_le_add_right hcost 1)
  exact Nat.add_le_add_right (Nat.add_le_add_right hm 1) _

#print axioms exponent_prepared_exact
#print axioms prepared_pair
end ATG.PaperIVUnaryPreparedPair1090
