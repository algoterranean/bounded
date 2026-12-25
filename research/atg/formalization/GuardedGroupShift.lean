import GuardedShiftSubstitution
import GuardedConditionalUnion

/-! Actual unary group input encoding, hardwired affine shifts and
single-coordinate gate realization for concatenated input blocks. -/
namespace ATG.GuardedOrbitCover
open ATG.GuardedGateCompiler ATG.CanonicalStrings ATG.NonstandardStrings
open ATG.ResidueCharacterApprox BigOperators
noncomputable section
variable {q N : Nat} [NeZero q]

def boolGroup (x : Fin N→Bool) : Fin N→ZMod q :=
  fun i=>if x i then 1 else 0

theorem groupBits_succ (g : Fin (N+1)→ZMod q) :
    groupBits g=symbolBits q (g 0) ++ groupBits (fun i:Fin N=>g i.succ) := by
  rw [groupBits,List.ofFn_succ,List.flatten_cons]
  rfl

theorem raw_append_left (l r : List Bool) (i : Nat) (h : i<l.length) :
    rawBit i (l++r) ↔ rawBit i l := by
  simp [rawBit,List.getElem?_append_left h]

theorem raw_append_right (l r : List Bool) (i : Nat) (h : l.length ≤ i) :
    rawBit i (l++r) ↔ rawBit (i-l.length) r := by
  simp [rawBit,List.getElem?_append_right h]

/-- A bit of the genuinely encoded translated vector depends on at
most one varying Boolean coordinate. No bound or runtime is presumed
on the unrelated fixed input block. -/
theorem shift_bit_local (g : Fin N→ZMod q) (j : Nat) :
    (∃ b : Bool,∀ x : Fin N→Bool,rawBit j (groupBits (boolGroup x+g)) ↔ b=true) ∨
    (∃ i : Fin N,∃ a b : Bool,∀ x : Fin N→Bool,
      rawBit j (groupBits (boolGroup x+g)) ↔ (if x i then b else a)=true) := by
  classical
  induction N generalizing j with
  | zero =>
    left
    refine ⟨false,?_⟩
    intro x
    simp [groupBits,rawBit]
  | succ N ih =>
    by_cases hj:j<q-1
    · right
      refine ⟨0,decide (rawBit j (symbolBits q (g 0))),
        decide (rawBit j (symbolBits q (1+g 0))),?_⟩
      intro x
      rw [groupBits_succ,raw_append_left _ _ _ (by rw [symbolBits_length]; exact hj)]
      by_cases h:x 0=true <;> simp [boolGroup,h]
    · obtain h|h := ih (fun i:Fin N=>g i.succ) (j-(q-1))
      · left
        obtain ⟨b,hb⟩:=h
        refine ⟨b,?_⟩
        intro x
        rw [groupBits_succ,raw_append_right _ _ _ (by rw [symbolBits_length]; omega),
          symbolBits_length]
        exact hb (fun i=>x i.succ)
      · right
        obtain ⟨i,a,b,hb⟩:=h
        refine ⟨i.succ,a,b,?_⟩
        intro x
        rw [groupBits_succ,raw_append_right _ _ _ (by rw [symbolBits_length]; omega),
          symbolBits_length]
        exact hb (fun i=>x i.succ)

def joinedInput (l r : List Bool) (side : Bool) := if side then l++r else r++l

def shiftedInput (side : Bool) (fixed : List Bool) (g : Fin N→ZMod q) (x : Fin N→Bool) :=
  joinedInput fixed (groupBits (boolGroup x+g)) side

def varSlots (x : Fin N→Bool) (j i : Nat) : Prop :=
  j=0 ∧ ∃ a:Fin N,a.val=i ∧ x a=true

theorem varSlots_eq (x : Fin N→Bool) (i : Fin N) :
    varSlots x 0 i.val ↔ x i=true := by
  simp [varSlots,Fin.val_inj]

theorem shiftedInput_bit_local (side : Bool) (fixed : List Bool) (g : Fin N→ZMod q) (j : Nat) :
    (∃ b : Bool,∀ x : Fin N→Bool,rawBit j (shiftedInput side fixed g x) ↔ b=true) ∨
    (∃ i : Fin N,∃ a b : Bool,∀ x : Fin N→Bool,
      rawBit j (shiftedInput side fixed g x) ↔ (if x i then b else a)=true) := by
  classical
  cases side
  · by_cases hj:j<N*(q-1)
    · obtain h|h:=shift_bit_local g j
      · left; obtain ⟨b,hb⟩:=h
        exact ⟨b,fun x=>(raw_append_left _ _ _ (by rw [groupBits_length];exact hj)).trans (hb x)⟩
      · right; obtain ⟨i,a,b,hb⟩:=h
        exact ⟨i,a,b,fun x=>(raw_append_left _ _ _ (by rw [groupBits_length];exact hj)).trans (hb x)⟩
    · left
      refine ⟨decide (rawBit (j-N*(q-1)) fixed),fun x=>?_⟩
      unfold shiftedInput joinedInput
      simp only [Bool.false_eq_true,if_false]
      rw [raw_append_right _ _ _ (by rw [groupBits_length];omega),groupBits_length]
      simp
  · by_cases hj:j<fixed.length
    · left
      refine ⟨decide (rawBit j fixed),fun x=>?_⟩
      unfold shiftedInput joinedInput
      simp only [if_true]
      rw [raw_append_left _ _ _ hj]
      simp
    · obtain h|h:=shift_bit_local g (j-fixed.length)
      · left; obtain ⟨b,hb⟩:=h
        exact ⟨b,fun x=>(raw_append_right fixed _ j (by omega)).trans (hb x)⟩
      · right; obtain ⟨i,a,b,hb⟩:=h
        exact ⟨i,a,b,fun x=>(raw_append_right fixed _ j (by omega)).trans (hb x)⟩

/-- Exact gate substitution for all translated bit-coordinate reads,
simultaneously for every Boolean input. Bounds are independent of
the hardwired group shift and the fixed other block. -/
theorem shifted_read_gate (m : Nat) (side : Bool) (fixed : List Bool)
    (g : Fin N→ZMod q) (j i : Nat) :
    ∃ R : MG,depthBound 1 R ∧ fanBound 1 R ∧ smallBound 0 R ∧
      ∀ x : Fin N→Bool,holds m (varSlots x) R ↔ inputBits (shiftedInput side fixed g x) j i := by
  classical
  by_cases hj:j=0
  · subst j
    obtain h|h := shiftedInput_bit_local side fixed g i
    · obtain ⟨b,hb⟩:=h
      refine ⟨.const b,trivial,trivial,trivial,fun x=>?_⟩
      simpa [holds,inputBits] using (hb x).symm
    · obtain ⟨a,b,c,hb⟩:=h
      refine ⟨unaryGate a.val b c,unaryGate_depth ..,unaryGate_fan _ _ _ _ (by omega),
        unaryGate_small ..,fun x=>?_⟩
      simpa [inputBits] using (unaryGate_correct m (varSlots x) a.val b c (x a)
        (varSlots_eq x a)).trans (hb x).symm
  · refine ⟨.const false,trivial,trivial,trivial,fun x=>?_⟩
    simp [holds,inputBits,hj]

theorem shifted_gate (m : Nat) (side : Bool) (fixed : List Bool)
    (g : Fin N→ZMod q) (T : MG) (D K H : Nat)
    (hD:depthBound D T) (hK:fanBound K T) (hH:smallBound H T) :
    ∃ T' : MG,depthBound (1+D) T' ∧ fanBound (max K 1) T' ∧ smallBound H T' ∧
      ∀ x : Fin N→Bool,holds m (varSlots x) T' ↔ holds m (inputBits (shiftedInput side fixed g x)) T := by
  classical
  choose R hR using shifted_read_gate m side fixed g
  refine ⟨substMG R T,substMG_depth R 1 (fun j i=>(hR j i).1) D T hD,
    substMG_fan R _ (fun j i=>fan_mono (le_max_right K 1) _ (hR j i).2.1) _
      (fan_mono (le_max_left K 1) _ hK),
    substMG_small R H (fun j i=>small_mono (Nat.zero_le H) _ (hR j i).2.2.1) _ hH,fun x=>?_⟩
  rw [substMG_correct]
  have he : (fun j i=>holds m (varSlots x) (R j i)) = inputBits (shiftedInput side fixed g x) := by
    funext j i
    exact propext ((hR j i).2.2.2 x)
  rw [he]

#print axioms groupBits_succ
#print axioms raw_append_left
#print axioms raw_append_right
#print axioms shift_bit_local
#print axioms varSlots_eq
#print axioms shiftedInput_bit_local
#print axioms shifted_read_gate
#print axioms shifted_gate
end
end ATG.GuardedOrbitCover
