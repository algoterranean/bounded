import PaperIVSeries1083ReferenceCore
import PaperIVSeries1082WordFormula

namespace ATG.PaperIVSeries1083
open ATG.PaperIVSeries1082 ATG.PaperIVSeries1082.Word
open PaperI.NativeFormula
set_option maxHeartbeats 1000000
local instance (X : List Bool) (i : Nat) : Decidable (bitAt X i) := inferInstanceAs (Decidable (X.getD i false=true))

theorem shifted_value (n : Nat) (f : Nat→Bool) :
    value (n+1) f=(f 0).toNat+2*value n (fun j=>f (j+1)) := by
  induction n with
  | zero=>simp [value]
  | succ n ih=>
    rw [value,ih,value,pow_succ]
    ring

theorem reversed_value (X : List Bool) (l : Nat) :
    value l (fun j=>X.getD (l-1-j) false)=binPrefix X l := by
  induction l with
  | zero=>rfl
  | succ l ih=>
    rw [shifted_value,binPrefix]
    have he : (fun j=>X.getD (l+1-1-(j+1)) false)=(fun j=>X.getD (l-1-j) false) := by
      funext j;rw [show l+1-1-(j+1)=l-1-j by omega]
    rw [he,ih]
    change (X.getD (l+1-1-0) false).toNat+2*binPrefix X l=
      2*binPrefix X l+(if bitAt X l then 1 else 0)
    simp only [Nat.add_sub_cancel_right,Nat.sub_zero]
    unfold bitAt
    have hh (a : Bool) : a.toNat=(if a=true then 1 else 0):=by cases a <;> rfl
    rw [hh];omega

theorem value_zero_tail (k l : Nat) (f : Nat→Bool) (hl:l≤k)
    (h:∀ j<k,l≤j→f j=false) : value k f=value l f := by
  induction k with
  | zero=>
    have he:l=0:=by omega
    rw [he]
  | succ k ih=>
    by_cases hEq:l=k+1
    · rw [hEq]
    · rw [value,h k (by omega) (by omega)]
      have he := ih (by omega) (fun j hj hjl=>h j (by omega) hjl)
      simp [he]

/-- Standard correctness of the precise bridge from the marked MSB
input coordinates to the little-endian common row. -/
theorem input_decode (k l : Nat) (X : List Bool) (f : Nat→Bool)
    (hl:l≤k)
    (hlo:∀ j<l,∃ i<l,i+j+1=l ∧ f j=X.getD i false)
    (hhi:∀ j<k,l≤j→f j=false) : value k f=binPrefix X l := by
  rw [value_zero_tail _ _ _ hl hhi,←reversed_value]
  apply value_congr
  intro j hj
  obtain ⟨i,hi,he,hv⟩:=hlo j hj
  rw [hv,show i=l-1-j by omega]

end ATG.PaperIVSeries1083
