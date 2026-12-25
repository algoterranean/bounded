import PaperIVUnaryModArith1090
namespace ATG.PaperIVUnaryPair1090
open ATG.PaperIVUnaryModArith1090 ATG.PaperIVPrimeConstruct1081 ATG.PaperIVSmallRemainder1088

abbrev UPair := List Unit × List Unit
def small (p : List Unit) (x : UPair) : Prop :=
  x.1.length<p.length ∧ x.2.length<p.length

def interpret (p : List Unit) (x : UPair) : Pair p.length :=
  (x.1.length,x.2.length)

structure PairRun where
  value : UPair
  ticks : Nat

/-- Actual bounded base-p arithmetic on the quadratic field's pair
encoding. Every modular product and sum is implemented as the
previous unary-small arithmetic, not a field oracle. -/
def uPairMul (p b : List Unit) (x y : UPair) : PairRun :=
  let ac := mulMod p x.1 y.1
  let bd := mulMod p x.2 y.2
  let bbd := mulMod p b bd.value
  let ad := mulMod p x.1 y.2
  let bc := mulMod p x.2 y.1
  let r := addMod p ac.value bbd.value
  let s := addMod p ad.value bc.value
  ⟨(r.value,s.value),ac.ticks+bd.ticks+bbd.ticks+ad.ticks+bc.ticks+r.ticks+s.ticks+1⟩

def pairCost (B : Nat) := 5*mulCost B+2*addCost B+1

theorem uPairMul_exact (p b : List Unit) (x y : UPair)
    (hp : 0<p.length) (hb : b.length<p.length)
    (hx : small p x) (hy : small p y) :
    small p (uPairMul p b x y).value ∧
    interpret p (uPairMul p b x y).value =
      pairMul (b.length:ZMod p.length) (interpret p x) (interpret p y) ∧
    (uPairMul p b x y).ticks≤pairCost p.length := by
  obtain ⟨hx1,hx2⟩ := hx
  obtain ⟨hy1,hy2⟩ := hy
  obtain ⟨hac,tac⟩ := mulMod_exact p x.1 y.1 hp hx1 hy1
  obtain ⟨hbd,tbd⟩ := mulMod_exact p x.2 y.2 hp hx2 hy2
  have hbd' : (mulMod p x.2 y.2).value.length<p.length := by rw [hbd]; exact Nat.mod_lt _ hp
  have hac' : (mulMod p x.1 y.1).value.length<p.length := by rw [hac]; exact Nat.mod_lt _ hp
  obtain ⟨hbbd,tbbd⟩ := mulMod_exact p b (mulMod p x.2 y.2).value hp hb hbd'
  have hbbd' : (mulMod p b (mulMod p x.2 y.2).value).value.length<p.length := by rw [hbbd]; exact Nat.mod_lt _ hp
  obtain ⟨had,tad⟩ := mulMod_exact p x.1 y.2 hp hx1 hy2
  obtain ⟨hbc,tbc⟩ := mulMod_exact p x.2 y.1 hp hx2 hy1
  have had' : (mulMod p x.1 y.2).value.length<p.length := by rw [had]; exact Nat.mod_lt _ hp
  have hbc' : (mulMod p x.2 y.1).value.length<p.length := by rw [hbc]; exact Nat.mod_lt _ hp
  obtain ⟨hr,tr⟩ := addMod_exact p (mulMod p x.1 y.1).value (mulMod p b (mulMod p x.2 y.2).value).value hp hac' hbbd'
  obtain ⟨hs,ts⟩ := addMod_exact p (mulMod p x.1 y.2).value (mulMod p x.2 y.1).value hp had' hbc'
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · change (addMod p _ _).value.length<p.length
    rw [hr]; exact Nat.mod_lt _ hp
  · change (addMod p _ _).value.length<p.length
    rw [hs]; exact Nat.mod_lt _ hp
  · apply Prod.ext
    · change ((addMod p (mulMod p x.1 y.1).value (mulMod p b (mulMod p x.2 y.2).value).value).value.length:ZMod p.length)=_
      rw [addMod_zmod _ _ _ hp hac' hbbd',mulMod_zmod _ _ _ hp hx1 hy1,
          mulMod_zmod _ _ _ hp hb hbd',mulMod_zmod _ _ _ hp hx2 hy2]
      simp [interpret,pairMul,mul_assoc]
    · change ((addMod p (mulMod p x.1 y.2).value (mulMod p x.2 y.1).value).value.length:ZMod p.length)=_
      rw [addMod_zmod _ _ _ hp had' hbc',mulMod_zmod _ _ _ hp hx1 hy2,mulMod_zmod _ _ _ hp hx2 hy1]
      rfl
  · unfold uPairMul pairCost
    dsimp
    omega

def uPairPow (p b : List Unit) (x : UPair) : List Unit → PairRun
  | [] => ⟨([()],[]),1⟩
  | _::t =>
    let r := uPairPow p b x t
    let z := uPairMul p b r.value x
    ⟨z.value,r.ticks+z.ticks+1⟩

theorem uPairPow_exact (p b : List Unit) (x : UPair) (e : List Unit)
    (hp : 1<p.length) (hb : b.length<p.length) (hx : small p x) :
    small p (uPairPow p b x e).value ∧
      interpret p (uPairPow p b x e).value=pairPow (b.length:ZMod p.length) (interpret p x) e.length ∧
      (uPairPow p b x e).ticks≤e.length*(pairCost p.length+1)+1 := by
  induction e with
  | nil => simp [uPairPow,small,interpret,pairPow,pairOne,hp,show 0<p.length by omega]
  | cons u e ih =>
    obtain ⟨hr,hv,ht⟩ := ih
    obtain ⟨hz,hzv,hzt⟩ := uPairMul_exact p b (uPairPow p b x e).value x (by omega) hb hr hx
    refine ⟨hz,?_,?_⟩
    · change interpret p (uPairMul p b (uPairPow p b x e).value x).value=_
      rw [hzv,hv,List.length_cons,pairPow]
    · change (uPairPow p b x e).ticks+(uPairMul p b (uPairPow p b x e).value x).ticks+1≤_
      rw [List.length_cons,Nat.add_mul,one_mul]
      omega

#print axioms uPairMul_exact
#print axioms uPairPow_exact
end ATG.PaperIVUnaryPair1090
