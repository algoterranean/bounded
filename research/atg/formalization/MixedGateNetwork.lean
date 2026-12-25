import MixedGateCompiler
import OppositeModNetwork

/-! Real padding from variable-fan Boolean/modular gate trees to the
common-fin-arity approximation network. Read leaves are relabeled to
variables or constants. No increase in depth, and size polynomial in
the padded fan bound at each fixed depth. -/
namespace ATG.MixedGateNetwork
open ATG.MixedGateCompiler ATG.BooleanFieldApprox ATG.PolynomialApproxComposition
open ATG.OppositeModNetwork ATG.BooleanTensorLower
noncomputable section

variable (p : Nat) [Fact p.Prime]
variable {I : Type*}

def pad {A : Type*} (k K : Nat) (f : Fin k→A) (z : A) (i : Fin K) : A :=
  if h : i.val<k then f ⟨i.val,h⟩ else z

def toNetwork (K : Nat) (R : Nat→Nat→Option I) : MG→Network p K I
  | .const b => .const b
  | .read j i => match R j i with | none => .const false | some a => .input a
  | .neg g => .neg (toNetwork K R g)
  | .all k f => .all (pad k K (fun i=>toNetwork K R (f i)) (.const true))
  | .any k f => .any (pad k K (fun i=>toNetwork K R (f i)) (.const false))
  | .mod a k f => if a<p then
      .modp (a:ZMod p) (pad k K (fun i=>toNetwork K R (f i)) (.const false)) else .const false

theorem depth_toNetwork (K : Nat) (R : Nat→Nat→Option I) (g : MG) (D : Nat)
    (hd : depthBound D g) : depth p (toNetwork p K R g)≤D := by
  induction g generalizing D with
  | const => simp [depth,toNetwork]
  | read j i => cases h:R j i <;> simp [depth,toNetwork,h]
  | neg g ih =>
    cases D with
    | zero => exact False.elim hd
    | succ d => exact Nat.succ_le_succ (ih _ hd)
  | all k f ih | any k f ih =>
    cases D with
    | zero => exact False.elim hd
    | succ d =>
      apply Nat.succ_le_succ
      apply Finset.sup_le
      intro i hi
      unfold pad
      split
      · exact ih _ _ (hd _)
      · exact Nat.zero_le _
  | mod a k f ih =>
    unfold toNetwork
    split
    · cases D with
      | zero => exact False.elim hd
      | succ d =>
        apply Nat.succ_le_succ
        apply Finset.sup_le
        intro i hi
        unfold pad
        split
        · exact ih _ _ (hd _)
        · exact Nat.zero_le _
    · exact Nat.zero_le _

theorem networkSize (K : Nat) (N : Network p K I) (D : Nat)
    (hd : depth p N≤D) : internalCount (lower (r:=1) p N)≤(K+2)^D := by
  induction N generalizing D with
  | const | input => simp [lower,internalCount]
  | neg g ih =>
    cases D with
    | zero => simp [depth] at hd
    | succ d =>
      have ht := ih d (Nat.le_of_succ_le_succ hd)
      simp only [lower,internalCount,Fin.sum_univ_one]
      rw [pow_succ]
      have hh : 1≤(K+2)^d := Nat.pow_pos (by omega)
      nlinarith
  | any f ih | all f ih | modp _ f ih =>
    cases D with
    | zero => simp [depth] at hd
    | succ d =>
      have he : ∀ i,depth p (f i)≤d := fun i=>
        (Finset.le_sup (f:=fun j=>depth p (f j)) (Finset.mem_univ i)).trans
          (Nat.le_of_succ_le_succ hd)
      have hs : (∑ i,internalCount (lower (r:=1) p (f i)))≤K*(K+2)^d := by
        calc
          _ ≤ ∑ _i:Fin K,(K+2)^d := Finset.sum_le_sum (fun i _=>ih _ _ (he i))
          _ = _ := by simp
      simp only [lower,internalCount]
      rw [pow_succ]
      have hh : 1≤(K+2)^d := Nat.pow_pos (by omega)
      nlinarith

noncomputable def enc (P : Prop) : ZMod p := by classical exact if P then 1 else 0

theorem enc_eq_zero (P : Prop) : enc p P=0 ↔ ¬P := by
  by_cases h:P <;> simp [enc,h]

theorem enc_eq_one (P : Prop) : enc p P=1 ↔ P := by
  by_cases h:P <;> simp [enc,h]

theorem enc_compl (P : Prop) : 1-enc p P=enc p (¬P) := by
  by_cases h:P <;> simp [enc,h]

theorem pad_count {k K : Nat} (hk : k≤K) (P : Fin k→Prop) :
    (by classical exact (Finset.univ.filter (pad k K P False)).card =
    (Finset.univ.filter P).card) := by
  classical
  let emb : Fin k→Fin K := Fin.castLE hk
  have he : Function.Injective emb := fun i j hij=>Fin.ext (congrArg (fun z : Fin K=>z.val) hij)
  have hsets : (Finset.univ.filter (pad k K P False)) =
      (Finset.univ.filter P).image emb := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,pad]
    split
    next h =>
      constructor
      · intro hi; exact ⟨⟨i.val,h⟩,hi,Fin.ext rfl⟩
      · rintro ⟨j,hj,heq⟩
        have hv := congrArg Fin.val heq
        have : j=(⟨i.val,h⟩ : Fin k) := Fin.ext hv
        simpa [←this] using hj
    next h =>
      constructor
      · exact False.elim
      · rintro ⟨j,hj,heq⟩
        have hv := congrArg Fin.val heq
        exact h (by simpa [←hv,emb] using j.isLt)
  rw [hsets,Finset.card_image_of_injective _ he]

theorem toNetwork_value (K r : Nat) (R : Nat→Nat→Option I) (x : I→Bool)
    (X : Nat→Nat→Prop) (hR : ∀ j i, X j i ↔ ∃ a, R j i=some a ∧ x a=true)
    (g : MG) (hf : fanBound K g) :
    trueValue (bitVec x) (lower (r:=r) p (toNetwork p K R g))=enc p (holds p X g) := by
  classical
  induction g with
  | const b => cases b <;> simp [toNetwork,lower,trueValue,holds,enc]
  | read j i =>
    cases h:R j i with
    | none => simp [toNetwork,h,lower,trueValue,holds,enc,hR,h]
    | some a =>
      simp [toNetwork,h,lower,trueValue,holds,enc,bitVec,hR]
  | neg g ih =>
    simp only [toNetwork,lower,trueValue,holds]
    rw [ih hf.2,enc_compl]
  | all k f ih =>
    have hpad : (fun i : Fin K=>trueValue (bitVec x)
        (lower (r:=r) p (pad k K (fun i=>toNetwork p K R (f i)) (.const true) i))) =
        (fun i=>enc p (pad k K (fun j=>holds p X (f j)) True i)) := by
      funext i
      unfold pad
      split
      · exact ih _ (hf.2 _)
      · simp [lower,trueValue,enc]
    have hall : (∀ i : Fin K, pad k K (fun j=>holds p X (f j)) True i) ↔
        ∀ j : Fin k,holds p X (f j) := by
      constructor
      · intro h j
        simpa [pad,j.isLt] using h (Fin.castLE hf.1 j)
      · intro h i
        unfold pad
        split <;> first | exact h _ | trivial
    simp only [toNetwork,lower,trueValue,holds]
    rw [hpad]
    unfold andTruth ATG.ArbitraryFieldChecks.trueOr
    have he : (∀ i : Fin K,1-enc p (pad k K (fun j=>holds p X (f j)) True i)=0) ↔
        ∀ j : Fin k,holds p X (f j) := by
      simp only [enc_compl,enc_eq_zero,not_not]
      exact hall
    simp only [he]
    by_cases h : ∀ j : Fin k,holds p X (f j) <;> simp [h,enc]
  | any k f ih =>
    have hpad : (fun i : Fin K=>trueValue (bitVec x)
        (lower (r:=r) p (pad k K (fun i=>toNetwork p K R (f i)) (.const false) i))) =
        (fun i=>enc p (pad k K (fun j=>holds p X (f j)) False i)) := by
      funext i
      unfold pad
      split
      · exact ih _ (hf.2 _)
      · simp [lower,trueValue,enc]
    have hall : (∀ i : Fin K, ¬pad k K (fun j=>holds p X (f j)) False i) ↔
        ¬ ∃ j : Fin k,holds p X (f j) := by
      rw [not_exists]
      constructor
      · intro h j
        simpa [pad,j.isLt] using h (Fin.castLE hf.1 j)
      · intro h i
        unfold pad
        split <;> first | exact h _ | trivial
    simp only [toNetwork,lower,trueValue,holds]
    rw [hpad]
    unfold ATG.ArbitraryFieldChecks.trueOr
    simp only [enc_eq_zero,hall]
    by_cases h : ∃ j : Fin k,holds p X (f j) <;> simp [h,enc]
  | mod a k f ih =>
    by_cases ha : a<p
    · simp only [toNetwork,if_pos ha,lower,trueValue,holds,modTruth]
      have hpad : (fun i : Fin K=>trueValue (bitVec x)
          (lower (r:=r) p (pad k K (fun i=>toNetwork p K R (f i)) (.const false) i))) =
          (fun i=>enc p (pad k K (fun j=>holds p X (f j)) False i)) := by
        funext i
        unfold pad
        split
        · exact ih _ (hf.2 _)
        · simp [lower,trueValue,enc]
      rw [hpad]
      have hs : (∑ i : Fin K,enc p (pad k K (fun j=>holds p X (f j)) False i)) =
          ((Finset.univ.filter (pad k K (fun j=>holds p X (f j)) False)).card : ZMod p) := by
        rw [←Finset.sum_boole]
        unfold enc
        congr 1
      rw [hs,pad_count hf.1]
      have hmod : (((Finset.univ.filter (fun i : Fin k=>holds p X (f i))).card : Nat) : ZMod p) =
          (a:ZMod p) ↔ (Finset.univ.filter (fun i : Fin k=>holds p X (f i))).card % p=a := by
        constructor
        · intro h
          have hv := congrArg ZMod.val h
          simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt ha] using hv
        · intro h
          rw [←ZMod.natCast_mod _ p,h]
      simp only [enc,hmod]
      congr 1
    · have hbad : ¬ (Finset.univ.filter (fun i : Fin k=>holds p X (f i))).card % p=a := by
        intro he
        exact ha (he ▸ Nat.mod_lt _ (Fact.out : p.Prime).pos)
      simp [toNetwork,ha,lower,trueValue,holds,enc,hbad]

#print axioms depth_toNetwork
#print axioms networkSize
#print axioms enc_eq_zero
#print axioms enc_eq_one
#print axioms enc_compl
#print axioms pad_count
#print axioms toNetwork_value
end
end ATG.MixedGateNetwork
