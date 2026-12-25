import PaperIVTwoPart1090
namespace ATG.PaperIVUnaryFieldTests1090
open ATG.PaperIVUnaryPrime1090 ATG.PaperIVUnaryModArith1090 ATG.PaperIVUnaryPair1090
open ATG.PaperIVTwoPart1090 ATG.PaperIVSmallRemainder1088 ATG.PaperIVPrimeConstruct1081
open ATG.PaperIVCRTSearch1089

/-- For residues represented by actual unary buffers below p, equality
of their base-field values reflects equality of the buffers. -/
theorem residue_inj (p x y : List Unit) (hp : 0<p.length)
    (hx : x.length<p.length) (hy : y.length<p.length) :
    (x.length:ZMod p.length)=(y.length:ZMod p.length) ↔ x=y := by
  letI : NeZero p.length := ⟨by omega⟩
  constructor
  · intro h
    have he := congrArg ZMod.val h
    rw [ZMod.val_natCast,ZMod.val_natCast,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] at he
    exact unitList_length_inj x y he
  · rintro rfl; rfl

theorem pair_inj (p : List Unit) (x y : UPair) (hp : 0<p.length)
    (hx : small p x) (hy : small p y) :
    interpret p x=interpret p y ↔ x=y := by
  constructor
  · intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext ((residue_inj p x.1 y.1 hp hx.1 hy.1).1 h1)
      ((residue_inj p x.2 y.2 hp hx.2 hy.2).1 h2)
  · rintro rfl; rfl

def uOrderTest (p b e : List Unit) (x : UPair) : TrialRun :=
  let larger := uPairPow p b x e
  let smaller := uPairPow p b x (half e).1
  ⟨decide (larger.value=([()],[]) ∧ smaller.value≠([()],[])),
    larger.ticks+smaller.ticks+8*(e.length+p.length+1)⟩

theorem uOrderTest_exact (p b e : List Unit) (x : UPair) (c : Nat)
    (hp : 1<p.length) (hb : b.length<p.length) (hx : small p x)
    (hc : 0<c) (he : e.length=2^c) :
    (uOrderTest p b e x).ok=orderTest (b.length:ZMod p.length) c (interpret p x) ∧
    (uOrderTest p b e x).ticks≤2*e.length*(pairCost p.length+1)+2+8*(e.length+p.length+1) := by
  obtain ⟨hl,vl,tl⟩ := uPairPow_exact p b x e hp hb hx
  obtain ⟨hs,vs,ts⟩ := uPairPow_exact p b x (half e).1 hp hb hx
  have hw : small p ([()],[]) := by simp [small,hp,show 0<p.length by omega]
  have ho : interpret p ([()],[])=pairOne p.length := by simp [interpret,pairOne]
  have eh : (half e).1.length=2^(c-1) := by
    rw [(half_exact e).1,he,show c=(c-1)+1 by omega,pow_succ]
    simp
  have hl' : (uPairPow p b x e).value=([()],[]) ↔
      pairPow (b.length:ZMod p.length) (interpret p x) (2^c)=pairOne p.length := by
    rw [←he,←vl,←ho,pair_inj _ _ _ (by omega) hl hw]
  have hs' : (uPairPow p b x (half e).1).value=([()],[]) ↔
      pairPow (b.length:ZMod p.length) (interpret p x) (2^(c-1))=pairOne p.length := by
    rw [←eh,←vs,←ho,pair_inj _ _ _ (by omega) hs hw]
  refine ⟨?_,?_⟩
  · unfold uOrderTest orderTest
    dsimp
    congr 1
    exact propext (and_congr hl' (not_congr hs'))
  · unfold uOrderTest
    dsimp
    have he' : (half e).1.length≤e.length := by rw [(half_exact e).1]; omega
    have ht := Nat.mul_le_mul_right (pairCost p.length+1) he'
    rw [Nat.mul_assoc]
    omega

#print axioms residue_inj
#print axioms pair_inj
#print axioms uOrderTest_exact
end ATG.PaperIVUnaryFieldTests1090
