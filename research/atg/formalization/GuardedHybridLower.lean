import GuardedHybridNetwork
import ResidueCharacterApprox
import ShiftedResidueBits
import Mathlib.Data.Nat.Log

/-! A fixed-depth polynomial-size MOD_p Boolean tree cannot compute MOD_q
for distinct primes. The approximation is on the actual Boolean cube.
Fixed suffix substitution is literal input replacement, preserving gate
occurrence count; the resulting q indicator approximants are combined
using the finite-field character error argument. -/
namespace ATG.GuardedHybridNetwork
open MvPolynomial BigOperators ATG.BooleanFieldApprox ATG.PolynomialApproxComposition
open ATG.BooleanTensorLower ATG.ShiftedResidueBits
open ATG.ResidueCharacterApprox ATG.GuardedPrefixTruthTable
noncomputable section

variable (p q : Nat) [Fact p.Prime] [Fact q.Prime]
variable {K H : Nat} {I : Type*} [Fintype I] [DecidableEq I]

def size (N : Network p K H I) : Nat :=
  internalCount (lower (r:=1) p N)

theorem count_lower (r : Nat) (N : Network p K H I) :
    internalCount (lower (r:=r) p N)=size p N := by
  induction N with
  | const | input => rfl
  | neg t ih => simp [lower,internalCount,size] at *
                exact ih
  | any f ih | all f ih =>
    simp only [lower,internalCount,size] at *
    congr 1
    exact Finset.sum_congr rfl (fun j _=>ih j)
  | modp a f ih | table a f ih =>
    simp only [lower,smallGate,internalCount,size] at *
    congr 1
    exact Finset.sum_congr rfl (fun j _=>ih j)

def restrict (t : Nat) : Network p K H (I ⊕ Fin q) → Network p K H I
  | .const b => .const b
  | .input (.inl i) => .input i
  | .input (.inr j) => .const (decide (j.val<t))
  | .neg N => .neg (restrict t N)
  | .any f => .any (fun i=>restrict t (f i))
  | .all f => .all (fun i=>restrict t (f i))
  | .modp a f => .modp a (fun i=>restrict t (f i))
  | .table a f => .table a (fun i=>restrict t (f i))

theorem restrict_depth (t : Nat) (N : Network p K H (I⊕Fin q)) :
    depth p (restrict p q t N)=depth p N := by
  induction N with
  | const => rfl
  | input i => cases i <;> rfl
  | neg N ih => simp [restrict,depth,ih]
  | any f ih | all f ih => simp [restrict,depth,ih]
  | modp a f ih | table a f ih => simp [restrict,depth,ih]

theorem restrict_size (r t : Nat) (N : Network p K H (I⊕Fin q)) :
    internalCount (lower (r:=r) p (restrict p q t N))=internalCount (lower (r:=r) p N) := by
  induction N with
  | const => rfl
  | input i => cases i <;> rfl
  | neg N ih => simp [restrict,lower,internalCount,ih]
  | any f ih | all f ih => simp [restrict,lower,internalCount,ih]
  | modp a f ih | table a f ih => simp [restrict,lower,smallGate,internalCount,ih]

theorem restrict_value (r t : Nat) (N : Network p K H (I⊕Fin q)) (x : I→Bool) :
    trueValue (bitVec x) (lower (r:=r) p (restrict p q t N)) =
      trueValue (bitVec (addBits q t x)) (lower (r:=r) p N) := by
  induction N with
  | const => rfl
  | input i => cases i <;> rfl
  | neg N ih => simp [restrict,lower,trueValue,ih]
  | any f ih | all f ih => simp [restrict,lower,trueValue,ih]
  | modp a f ih | table a f ih => simp [restrict,lower,smallGate,trueValue,ih]

theorem booleanApprox (r : Nat) (hr : 0<r) (N : Network p K H I)
    (f : (I→Bool)→ZMod p)
    (hf : ∀ x,trueValue (bitVec x) (lower (r:=r) p N)=f x) :
    ∃ P : MvPolynomial I (ZMod p),
      P.totalDegree≤(max H (r*(p-1)))^(depth p N) ∧
      (Finset.univ.filter (fun x=>evalBool P x≠f x)).card*p^r≤
        2^(Fintype.card I)*size p N := by
  classical
  let X := Finset.univ.image (bitVec (K:=ZMod p) (I:=I))
  have hbin : ∀ y∈X,∀ i,y i=0 ∨ y i=1 := by
    intro y hy i
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hy
    cases h:x i <;> simp [bitVec,h]
  obtain ⟨R,hD,hE⟩ := one_seed_network p X N hr hbin
  refine ⟨approximation R (lower (r:=r) p N),hD,?_⟩
  rw [count_lower p r N] at hE
  have hc : X.card=2^(Fintype.card I) := by
    dsimp [X]
    rw [Finset.card_image_of_injective _ (ATG.OppositeModNetwork.bitVec_inj p),Finset.card_univ,Fintype.card_fun]
    simp
  rw [hc] at hE
  have he : (Finset.univ.filter (fun x=>evalBool (approximation R (lower (r:=r) p N)) x≠f x)).card =
      countWhere X (fun x=>eval x (approximation R (lower (r:=r) p N)) ≠
        trueValue x (lower (r:=r) p N)) := by
    let S := Finset.univ.filter (fun x=>evalBool (approximation R (lower (r:=r) p N)) x≠f x)
    have heq : S.image (bitVec (K:=ZMod p)) =
        X.filter (fun x=>eval x (approximation R (lower (r:=r) p N)) ≠
          trueValue x (lower (r:=r) p N)) := by
      ext y
      simp only [S,X,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,rfl⟩,by simpa only [evalBool,hf] using hx⟩
      · rintro ⟨⟨x,rfl⟩,hx⟩
        exact ⟨x,by simpa only [evalBool,hf] using hx,rfl⟩
    calc
      S.card = (S.image (bitVec (K:=ZMod p))).card := (Finset.card_image_of_injective _ (ATG.OppositeModNetwork.bitVec_inj p)).symm
      _ = _ := by
        unfold countWhere
        congr 1
        ext y
        simpa only [Finset.mem_filter] using Finset.ext_iff.mp heq y
  rw [he]
  exact hE

/-- Exact finite contradiction with no asymptotic or oracle premise. -/
theorem finite_mod_impossible (hpq : p≠q) (N : Network p K H (I⊕Fin q))
    (r d s : Nat) (hr : 0<r)
    (hd : (max H (r*(p-1)))^(depth p N)≤d)
    (hgap : d+s+s<Fintype.card I)
    (hwidth : 16*(Fintype.card I-2*s-1)^2≤Fintype.card I/2+1)
    (hsmall : 8*q*size p N < 3*p^r) :
    ¬ ∀ x : (I⊕Fin q)→Bool,
      trueValue (bitVec x) (lower (r:=r) p N) =
      (if weight x % q=0 then 1 else 0) := by
  classical
  intro htrue
  have hq := (Fact.out : q.Prime).pos
  have hA : ∀ j : Fin q, ∃ P : MvPolynomial I (ZMod p),
      P.totalDegree≤d ∧ (indicatorErrors p q (fun _=>P) j).card*p^r≤
        2^(Fintype.card I)*size p N := by
    intro j
    have hF : ∀ x : I→Bool,
        trueValue (bitVec x) (lower (r:=r) p (restrict p q (shift q j.val) N)) =
          indicator p q j x := by
      intro x
      rw [restrict_value,htrue]
      have hp := padded_zero_iff q j.val x hq j.isLt
      have he : weight (addBits q (shift q j.val) x)%q=0 ↔ residue q x=j := by
        rw [←Fin.val_inj]
        exact hp
      simp [indicator,he]
    obtain ⟨P,hPD,hPE⟩ := booleanApprox p r hr (restrict p q (shift q j.val) N) (indicator p q j) hF
    rw [restrict_depth] at hPD
    have hsize : size p (restrict p q (shift q j.val) N)=size p N := by
      exact restrict_size p q 1 _ _
    rw [hsize] at hPE
    refine ⟨P,hPD.trans hd,?_⟩
    convert hPE using 1
  choose P hP hE using hA
  have hEs : (∑ j : Fin q,(indicatorErrors p q P j).card)*p^r ≤
      q*(2^(Fintype.card I)*size p N) := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _j : Fin q,2^(Fintype.card I)*size p N := Finset.sum_le_sum (fun j _=>by
        have hh := hE j
        convert hh using 1)
      _ = _ := by simp
  have hl := incompatible_small_error p q hpq P d s hP hgap hwidth
  have h1 := Nat.mul_le_mul_right (p^r) hl
  have h2 := Nat.mul_le_mul_left 8 hEs
  have h2' : 8*(∑ j : Fin q,(indicatorErrors p q P j).card)*p^r ≤
      2^(Fintype.card I)*(8*q*size p N) := by
    calc
      _ = 8*((∑ j : Fin q,(indicatorErrors p q P j).card)*p^r) := by ac_rfl
      _ ≤ 8*(q*(2^(Fintype.card I)*size p N)) := h2
      _ = _ := by ac_rfl
  have h3 : 2^(Fintype.card I)*(3*p^r) ≤ 2^(Fintype.card I)*(8*q*size p N) := by
    calc
      _ = 3*2^(Fintype.card I)*p^r := by ac_rfl
      _ ≤ _ := h1.trans h2'
  exact (not_lt_of_ge (Nat.le_of_mul_le_mul_left h3 (by positivity))) hsmall

#print axioms count_lower
#print axioms restrict_depth
#print axioms restrict_size
#print axioms restrict_value
#print axioms booleanApprox
#print axioms finite_mod_impossible

end
end ATG.GuardedHybridNetwork
