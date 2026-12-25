import GuardedGateCompiler
import GuardedHybridScale
import MixedGateModLower

/-! Real padding from variable-fan Boolean/modular gate trees to the
common-fin-arity approximation network. Read leaves are relabeled to
variables or constants. No increase in depth, and size polynomial in
the padded fan bound at each fixed depth. -/
namespace ATG.GuardedGateNetwork
open ATG.GuardedGateCompiler ATG.PolynomialApproxComposition
open ATG.BooleanFieldApprox (andTruth modTruth)
open ATG.GuardedHybridNetwork ATG.BooleanTensorLower ATG.GuardedPrefixTruthTable ATG.ResidueCharacterApprox
noncomputable section

variable (p : Nat) [Fact p.Prime]
variable {I : Type*}

def pad {A : Type*} (k K : Nat) (f : Fin k→A) (z : A) (i : Fin K) : A :=
  if h : i.val<k then f ⟨i.val,h⟩ else z

def toNetwork (K H : Nat) (R : Nat→Nat→Option I) : MG→ATG.GuardedHybridNetwork.Network p K H I
  | .const b => .const b
  | .read j i => match R j i with | none => .const false | some a => .input a
  | .neg g => .neg (toNetwork K H R g)
  | .all k f => .all (pad k K (fun i=>toNetwork K H R (f i)) (.const true))
  | .any k f => .any (pad k K (fun i=>toNetwork K H R (f i)) (.const false))
  | .mod a k f => if a<p then
      .modp (a:ZMod p) (pad k K (fun i=>toNetwork K H R (f i)) (.const false)) else .const false
  | .table k f c => if hk:k≤H then
      .table (fun x=>f (fun i=>x (Fin.castLE hk i)))
        (pad k H (fun i=>toNetwork K H R (c i)) (.const false))
      else .const false

theorem depth_toNetwork (K H : Nat) (R : Nat→Nat→Option I) (g : MG) (D : Nat)
    (hd : depthBound D g) : depth p (toNetwork p K H R g)≤D := by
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

  | table k f c ih =>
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

theorem toNetwork_value (K H r : Nat) (R : Nat→Nat→Option I) (x : I→Bool)
    (X : Nat→Nat→Prop) (hR : ∀ j i, X j i ↔ ∃ a, R j i=some a ∧ x a=true)
    (g : MG) (hf : fanBound K g) (hs : smallBound H g) :
    trueValue (bitVec x) (lower (r:=r) p (toNetwork p K H R g))=enc p (holds p X g) := by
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
    rw [ih hf.2 hs,enc_compl]
  | all k f ih =>
    have hpad : (fun i : Fin K=>trueValue (bitVec x)
        (lower (r:=r) p (pad k K (fun i=>toNetwork p K H R (f i)) (.const true) i))) =
        (fun i=>enc p (pad k K (fun j=>holds p X (f j)) True i)) := by
      funext i
      unfold pad
      split
      · exact ih _ (hf.2 _) (hs _)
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
        (lower (r:=r) p (pad k K (fun i=>toNetwork p K H R (f i)) (.const false) i))) =
        (fun i=>enc p (pad k K (fun j=>holds p X (f j)) False i)) := by
      funext i
      unfold pad
      split
      · exact ih _ (hf.2 _) (hs _)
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
          (lower (r:=r) p (pad k K (fun i=>toNetwork p K H R (f i)) (.const false) i))) =
          (fun i=>enc p (pad k K (fun j=>holds p X (f j)) False i)) := by
        funext i
        unfold pad
        split
        · exact ih _ (hf.2 _) (hs _)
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
  | table k f c ih =>
    have hk : k≤H := hs.1
    rw [toNetwork,dif_pos hk]
    simp only [lower,smallGate,trueValue,tableTruth,holds]
    have he : (fun i : Fin k=>decodeBool
      (fun j : Fin H=>trueValue (bitVec x)
        (lower (r:=r) p (pad k H (fun v=>toNetwork p K H R (c v)) (.const false) j)))
        (Fin.castLE hk i))=(fun i=>decide (holds p X (c i))) := by
      funext i
      simp only [decodeBool,pad,Fin.castLE,Fin.val_castLE,i.isLt,dif_pos]
      rw [ih i (hf.2 i) (hs.2 i)]
      simp [enc_eq_one]
    simp only [he,enc]
    by_cases hval : f (fun i=>decide (holds p X (c i)))=true <;> simp [hval]

variable (q : Nat) [Fact q.Prime]

theorem eventual_guarded_gate_impossible (hpq : p≠q) (C A B L D : Nat)
    (hA : 1≤A) (hAB : A<B) :
    ∃ t₀, ∀ t≥t₀,∀ K H n,
      K+H+2≤2^(C*t^L) → H≤2^(C*t^A) → 2^(t^B)≤n →
      ∀ (g : MG) (R : Nat→Nat→Option (Fin n⊕Fin q)),
        depthBound D g → fanBound K g → smallBound H g →
        ¬ ∀ x : (Fin n⊕Fin q)→Bool,
          holds p (fun j i=>∃ a,R j i=some a ∧ x a=true) g ↔ weight x%q=0 := by
  obtain ⟨t₀,h⟩:=eventual_guarded_mod_impossible p q hpq C A B L D hA hAB
  refine ⟨t₀,fun t ht K H n hK hH hn g R hD hF hSmall htarg=>?_⟩
  apply h t ht K H n hK hH hn (toNetwork p K H R g) (depth_toNetwork p K H R g D hD)
  intro x
  rw [toNetwork_value p K H 1 R x _ (fun _ _=>Iff.rfl) g hF hSmall]
  simp only [enc,htarg]

/-- Same theorem with actual indexed raw input length n+q. -/
theorem eventual_guarded_gate_impossible_fin (hpq : p≠q) (C A B L D : Nat)
    (hA : 1≤A) (hAB : A<B) :
    ∃ t₀, ∀ t≥t₀,∀ K H n,
      K+H+2≤2^(C*t^L) → H≤2^(C*t^A) → 2^(t^B)≤n →
      ∀ (g : MG) (R : Nat→Nat→Option (Fin (n+q))),
        depthBound D g → fanBound K g → smallBound H g →
        ¬ ∀ x : Fin (n+q)→Bool,
          holds p (fun j i=>∃ a,R j i=some a ∧ x a=true) g ↔ weight x%q=0 := by
  obtain ⟨t₀,h⟩:=eventual_guarded_gate_impossible p q hpq C A B L D hA hAB
  refine ⟨t₀,fun t ht K H n hK hH hn g R hD hF hS htarg=>?_⟩
  let e : Fin n⊕Fin q ≃ Fin (n+q) := finSumFinEquiv
  let R' : Nat→Nat→Option (Fin n⊕Fin q) := fun j i=>(R j i).map e.symm
  apply h t ht K H n hK hH hn g R' hD hF hS
  intro x
  have hslot : (fun j i=>∃ a,R' j i=some a ∧ x a=true) =
      (fun j i=>∃ a,R j i=some a ∧ (x∘e.symm) a=true) := by
    funext j i
    apply propext
    simp only [R',Option.map_eq_some_iff,Function.comp_apply]
    constructor
    · rintro ⟨a,⟨b,hb,rfl⟩,hx⟩; exact ⟨b,hb,hx⟩
    · rintro ⟨b,hb,hx⟩; exact ⟨e.symm b,⟨b,hb,rfl⟩,hx⟩
  rw [hslot,htarg,ATG.MixedGateNetwork.weight_equiv e.symm x]

#print axioms eventual_guarded_gate_impossible
#print axioms eventual_guarded_gate_impossible_fin
#print axioms depth_toNetwork
#print axioms enc_eq_zero
#print axioms enc_eq_one
#print axioms enc_compl
#print axioms pad_count
#print axioms toNetwork_value
end
end ATG.GuardedGateNetwork
