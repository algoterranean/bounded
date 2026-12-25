import PaperIVFixedWitness1088
import PNP.Complexity.ForwardNP.Foundations
import PNP.Complexity.TimeComplexity
namespace ATG.PaperIVNativeCounting1088
open PNP.TM PNP.Complexity PNP.Strings
open ATG.PaperIVCoordinate1077
open ATG.PaperIVCoordinate1087 ATG.PaperIVFixedWitness1088

/-- Actual native, deterministic, clocked verifier with an exact polynomial
witness width. The running-state machine is fixed, not chosen per input.
The pair coding is the genuine self-delimiting 00/11 bit doubling and 01
separator, so witnesses never alias distinct input strings. -/
structure ClockVerifier where
  states : Nat
  tm : TM states
  width : PNP.Complexity.Polynomial
  clock : PNP.Complexity.Polynomial

def clockBudget (V : ClockVerifier) (x : List Bool) : Nat :=
  PNP.Complexity.Polynomial.eval V.clock
    (2*x.length+2+PNP.Complexity.Polynomial.eval V.width x.length)

def clockAccept (V : ClockVerifier) (x w : List Bool) : Bool :=
  (steps V.tm (initConfig V.tm (encodeSD x w)) (clockBudget V x)).state.isAccept

def nativeCount (V : ClockVerifier) (x : List Bool) : Nat :=
  ((masks (PNP.Complexity.Polynomial.eval V.width x.length)).filter
    (clockAccept V x)).length

/-- Verifier-based counting classes for the precise native finite-state
single-tape model. Reject/timeout are both nonaccepting. As usual, the
function counts distinct fixed-width certificates, not histories or
padding multiplicities. -/
def InHashP (f : List Bool → Nat) : Prop :=
  ∃ V : ClockVerifier, ∀ x, nativeCount V x=f x

def InModP (p : Nat) (L : List Bool → Prop) : Prop :=
  ∃ V : ClockVerifier, ∀ x, L x ↔ nativeCount V x%p≠0

theorem selfDelimiting_injective {x w y z : List Bool}
    (h : encodeSD x w=encodeSD y z) : x=y ∧ w=z := by
  have hh := congrArg parseSD h
  rw [decode_encodeSD,decode_encodeSD] at hh
  exact Prod.mk.inj (Option.some.inj hh)

theorem clockBudget_exact (V : ClockVerifier) (x w : List Bool)
    (h : w.length=PNP.Complexity.Polynomial.eval V.width x.length) :
    clockBudget V x=PNP.Complexity.Polynomial.eval V.clock (encodeSD x w).length := by
  rw [encodeSD_length,h]; rfl

theorem clockBudget_polynomial (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial, ∀ x, clockBudget V x =
      PNP.Complexity.Polynomial.eval p x.length := by
  refine ⟨PNP.Complexity.Polynomial.compose V.clock
    (PNP.Complexity.Polynomial.add [2,2] V.width), ?_⟩
  intro x
  rw [PNP.Complexity.Polynomial.eval_compose,PNP.Complexity.Polynomial.eval_add]
  change PNP.Complexity.Polynomial.eval V.clock (2*x.length+2+_) =
    PNP.Complexity.Polynomial.eval V.clock ((2+x.length*(2+x.length*0))+_)
  congr 1
  simp
  omega

theorem steps_frozen (M : TM n) (c : Config n) (hc : c.IsHalted) :
    ∀ t, steps M c t=c := by
  intro t; induction t with
  | zero => rfl
  | succ t ih => rw [steps_succ,ih,halted_stays hc]

theorem state_isAccept (s : MachineState n) :
    s.isAccept=true ↔ s=MachineState.halted HaltState.accept := by
  cases s with
  | running i => simp [MachineState.isAccept]
  | halted h => cases h <;> simp [MachineState.isAccept]

theorem clockAccept_iff (V : ClockVerifier) (x w : List Bool) :
    clockAccept V x w=true ↔ acceptsIn V.tm (encodeSD x w) (clockBudget V x) := by
  rw [clockAccept,state_isAccept]
  constructor
  · intro h
    exact ⟨_,le_rfl,h⟩
  · rintro ⟨i,hi,ha⟩
    have he : (steps V.tm (initConfig V.tm (encodeSD x w)) i).IsHalted := ⟨_,ha⟩
    have hh := steps_frozen V.tm _ he (clockBudget V x-i)
    rw [← steps_add, Nat.add_sub_of_le hi] at hh
    rw [hh,ha]

theorem ordinary_accepts_at_clock (V : ClockVerifier) (x w : List Bool)
    (h : haltsIn V.tm (encodeSD x w) (clockBudget V x)) :
    clockAccept V x w=true ↔ accepts V.tm (encodeSD x w) := by
  rw [clockAccept_iff]
  constructor
  · exact acceptsIn_implies_accepts
  · rintro ⟨j,hj⟩
    by_cases hj' : j≤clockBudget V x
    · exact ⟨_,hj',hj⟩
    · have ht : clockBudget V x≤j := by omega
      obtain ⟨hs,hh⟩ := h
      have hf := steps_frozen V.tm (steps V.tm (initConfig V.tm (encodeSD x w)) (clockBudget V x)) ⟨hs,hh⟩ (j-clockBudget V x)
      rw [← steps_add,Nat.add_sub_of_le ht] at hf
      refine ⟨_,le_rfl,?_⟩
      rw [← hf,hj]

theorem nativeCount_card (V : ClockVerifier) (x : List Bool) :
    nativeCount V x=Nat.card {w : List Bool // w.length =
      PNP.Complexity.Polynomial.eval V.width x.length ∧
      acceptsIn V.tm (encodeSD x w) (clockBudget V x)} := by
  rw [nativeCount,count_card]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun w => and_congr_right' (clockAccept_iff V x w))

theorem nativeCount_bound (V : ClockVerifier) (x : List Bool) :
    nativeCount V x≤2^(PNP.Complexity.Polynomial.eval V.width x.length) := by
  rw [nativeCount,←genuine_mask_card]
  exact List.length_filter_le _ _

theorem nativeCount_ordinary (V : ClockVerifier) (x : List Bool)
    (h : ∀ w, w.length=PNP.Complexity.Polynomial.eval V.width x.length →
      haltsIn V.tm (encodeSD x w) (clockBudget V x)) :
    nativeCount V x=Nat.card {w : List Bool //
      w.length=PNP.Complexity.Polynomial.eval V.width x.length ∧
      accepts V.tm (encodeSD x w)} := by
  rw [nativeCount,count_card]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun w => and_congr_right (fun hw => ordinary_accepts_at_clock V x w (h w hw)))

theorem coordinate_native_bridge (V : ClockVerifier) (d : Nat)
    (hw : ∀ k, PNP.Complexity.Polynomial.eval V.width k=k)
    (hv : ∀ x w, w.length=x.length → clockAccept V x w=fixedVerify d x w) :
    ∀ x, nativeCount V x=acceptedCount d x := by
  intro x
  rw [← fixedCount_exact,nativeCount,hw,fixedCount]
  congr 1
  apply List.filter_congr
  intro w hm
  exact hv x w ((mem_masks_iff _ _).1 hm)

theorem coordinate_hashP_of_native (V : ClockVerifier) (d : Nat)
    (hw : ∀ k, PNP.Complexity.Polynomial.eval V.width k=k)
    (hv : ∀ x w, w.length=x.length → clockAccept V x w=fixedVerify d x w) :
    InHashP (acceptedCount d) :=
  ⟨V,coordinate_native_bridge V d hw hv⟩

theorem hashP_mod (f : List Bool → Nat) (p : Nat)
    (hf : InHashP f) : InModP p (fun x => f x%p≠0) := by
  obtain ⟨V,hV⟩ := hf
  exact ⟨V,fun x => by rw [hV]⟩

#print axioms selfDelimiting_injective
#print axioms clockBudget_exact
#print axioms clockBudget_polynomial
#print axioms steps_frozen
#print axioms state_isAccept
#print axioms clockAccept_iff
#print axioms ordinary_accepts_at_clock
#print axioms nativeCount_card
#print axioms nativeCount_bound
#print axioms nativeCount_ordinary
#print axioms coordinate_native_bridge
#print axioms coordinate_hashP_of_native
#print axioms hashP_mod
end ATG.PaperIVNativeCounting1088
