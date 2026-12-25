import PaperIMFVNamedValid
import PaperIStandardClocked

/-! Arbitrary valid raw MFV inputs have genuine standard complete
evaluation arrays; all supplied evaluations agree at every physical
nonzero heap position. This is semantic, before the actual native
bottom-up machine is certified. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.CanonicalStrings ATG.NonstandardStrings PaperI.Native PaperI.NativeFormula
open PaperI.StandardClocked
noncomputable section
set_option maxHeartbeats 1800000

def heapValue (a : Nat) (F : Bits) (v : Nat) : Bool :=
  if v=0 then false
  else if a≤v then F.getD (2*a+1+(v-a)) false
  else if F.getD (a+1+v) false then heapValue a F (2*v) && heapValue a F (2*v+1)
  else heapValue a F (2*v) || heapValue a F (2*v+1)
termination_by a-v

theorem heapValue_leaf (a : Nat) (F : Bits) (j : Nat) (ha:0<a) :
    heapValue a F (a+j)=F.getD (2*a+1+j) false := by
  rw [heapValue,if_neg (by omega),if_pos (by omega),show a+j-a=j by omega]

theorem heapValue_gate (a : Nat) (F : Bits) (v : Nat) (hv:0<v) (hva:v<a) :
    heapValue a F v=(if F.getD (a+1+v) false then heapValue a F (2*v) && heapValue a F (2*v+1)
      else heapValue a F (2*v) || heapValue a F (2*v+1)) := by
  rw [heapValue,if_neg (by omega),if_neg (by omega)]

def standardHeapArray (a : Nat) (F : Bits) : Bits :=
  trim (List.ofFn fun v : Fin (2*a)=>heapValue a F v.val)

theorem standardHeapArray_bit (a : Nat) (F : Bits) (v : Nat) (hv:v<2*a) :
    bitAt (standardHeapArray a F) v↔heapValue a F v=true := by
  unfold standardHeapArray
  change ATG.NonstandardStrings.rawBit v (trim _)↔_ -- normalize Boolean proposition via trim_bit
  rw [trim_bit]
  simp [rawBit,hv]

theorem standardHeapArray_eval (a : Nat) (F : Bits) (hV:ValidAt a F) :
    HeapEval a F (standardHeapArray a F) := by
  refine ⟨hV,?_,?_,?_⟩
  · unfold standardHeapArray
    exact (trim_length _).trans (by simp)
  · intro j hj
    rw [standardHeapArray_bit _ _ _ (by omega),heapValue_leaf _ _ _ (by have:=hV.1;omega)]
    rfl
  · intro v hv hv0
    rw [standardHeapArray_bit _ _ _ (by omega),standardHeapArray_bit _ _ _ (by omega),
      standardHeapArray_bit _ _ _ (by omega),heapValue_gate _ _ _ (by omega) hv]
    unfold bitAt
    cases h:F.getD (a+1+v) false <;> simp [h,Bool.and_eq_true,Bool.or_eq_true]

theorem heapValue_forced (a : Nat) (F Y : Bits) (he:HeapEval a F Y) (v : Nat) (hv:0<v) (hva:v<2*a) :
    bitAt Y v↔heapValue a F v=true := by
  by_cases hl:a≤v
  · let j:=v-a
    have hj:j<a := by unfold j;omega
    have hEq:a+j=v := by unfold j;omega
    have hh:=he.2.2.1 j hj
    rw [←hEq,heapValue_leaf _ _ _ (by have:=he.1.1;omega)]
    exact hh
  · rw [heapValue_gate _ _ _ hv (by omega),he.2.2.2 v (by omega) hv,
      heapValue_forced a F Y he (2*v) (by omega) (by omega),
      heapValue_forced a F Y he (2*v+1) (by omega) (by omega)]
    unfold bitAt
    cases h:F.getD (a+1+v) false <;> simp [h,Bool.and_eq_true,Bool.or_eq_true]
termination_by a-v

theorem validAt_unique (a b : Nat) (F : Bits) (ha:ValidAt a F) (hb:ValidAt b F) : a=b := by
  have h1:=ha.2.1;have h2:=hb.2.1;omega

theorem standard_valid_mfv (V : stdCanonical.Str) :
    ValidMFVI stdCanonical V↔∃ a,ValidAt a V.val := by
  unfold ValidMFVI
  rw [PaperI.PrefixStandard.std_evalI]
  exact validMFV_standard V.val _

theorem standard_pos_mfv (V : stdCanonical.Str) (a : Nat) (hV:ValidAt a V.val) :
    PosMFV stdCanonical V↔heapValue a V.val 1=true := by
  constructor
  · rintro ⟨Y,hY⟩
    rw [PaperI.PrefixStandard.std_evalI] at hY
    have hS:(fun i=>(if i=0 then V else Y).val)=(fun i=>if i=0 then V.val else Y.val) := by
      funext i;by_cases h:i=0 <;> simp [h]
    rw [hS] at hY
    obtain ⟨b,hb⟩:=(mfvEval_standard _ _ _).mp hY.1
    have he:b=a := validAt_unique b a _ hb.1 hV
    subst b
    exact (heapValue_forced _ _ _ hb 1 (by decide) (by have:=hV.1;omega)).mp hY.2
  · intro h
    let Y : stdCanonical.Str:=⟨standardHeapArray a V.val,trim_canon _⟩
    refine ⟨Y,?_⟩
    rw [PaperI.PrefixStandard.std_evalI]
    have hS:(fun i=>(if i=0 then V else Y).val)=(fun i=>if i=0 then V.val else Y.val) := by
      funext i;by_cases h:i=0 <;> simp [h]
    rw [hS]
    refine ⟨(mfvEval_standard _ _ _).mpr ⟨a,standardHeapArray_eval _ _ hV⟩,?_⟩
    exact (standardHeapArray_bit _ _ 1 (by have:=hV.1;omega)).mpr h

#print axioms heapValue_leaf
#print axioms heapValue_gate
#print axioms standardHeapArray_bit
#print axioms standardHeapArray_eval
#print axioms heapValue_forced
#print axioms validAt_unique
#print axioms standard_valid_mfv
#print axioms standard_pos_mfv
end
end PaperI.MFV
