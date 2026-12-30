import Std
namespace R2937
-- none = actual bounded verifier timed out; some none = true NO;
-- some (some a) = true YES with complete native Val witness.
abbrev Outcome (W : Type) := Option (Option W)

def choose {W : Type} (val : W→Bool) (batch : List W) (r : Outcome W) : Option W :=
  match batch.find? val with
  | some a => some a
  | none => r.getD none

def safe {W : Type} (val : W→Bool) (r : Outcome W) : Prop :=
  match r with
  | none => True
  | some none => ∀ w,val w=false
  | some (some a) => val a=true

def packet {W : Type} (val : W→Bool) (verdict : Option W) (w : W) : Bool :=
  match verdict with
  | none => !val w
  | some a => val a

theorem chosen_yes {W : Type} (val : W→Bool) (batch : List W) (r : Outcome W)
    (hr : safe val r) (a : W) (h : choose val batch r=some a) :
    val a=true := by
  unfold choose at h
  split at h
  · rename_i v he
    have hv := List.find?_some he
    have hva : v=a := Option.some.inj h
    simpa [←hva] using hv
  · cases r with
    | none=>simp at h
    | some r=>
      cases r with
      | none=>simp at h
      | some b=>
        simp at h
        subst b
        exact hr

theorem no_batch_valid {W : Type} (val : W→Bool) (batch : List W) (r : Outcome W)
    (h : choose val batch r=none) :
    ∀ w∈batch,val w=false := by
  unfold choose at h
  split at h
  · contradiction
  · rename_i he
    intro w hw
    have hv := List.find?_eq_none.mp he w hw
    cases h : val w <;> simp_all

theorem first_valid {W : Type} (val : W→Bool) (batch : List W) (r : Outcome W)
    (hr : safe val r) (w : W) (hw : w∈batch) :
    packet val (choose val batch r) w=true := by
  cases h : choose val batch r with
  | none => simp [packet,no_batch_valid val batch r h w hw]
  | some a => exact chosen_yes val batch r hr a h

theorem repeated_failure {W : Type} (val : W→Bool) (batch : List W) (r : Outcome W)
    (hr : safe val r) (w : W)
    (h : packet val (choose val batch r) w=false) :
    choose val batch r=none ∧ r=none ∧ val w=true ∧
      (∀ x∈batch,val x=false) := by
  cases he : choose val batch r with
  | some a =>
    rw [he] at h
    have hv := chosen_yes val batch r hr a he
    simp [packet,hv] at h
  | none =>
    have hv : val w=true := by simpa [he,packet] using h
    refine ⟨rfl,?_,hv,no_batch_valid val batch r he⟩
    cases r with
    | none => rfl
    | some r =>
      cases r with
      | none =>
        have hh : val w=false := hr w
        simp [hv] at hh
      | some a =>
        unfold choose at he
        split at he <;> simp at he

theorem timeout_width {W : Type} (val : W→Bool) (batch : List W)
    (r : Outcome W) (hr : safe val r) (w : W)
    (widths : List Nat) (cap : Nat)
    (complete_small : ∀ k∈widths,k≤cap→r≠none)
    (h : packet val (choose val batch r) w=false) :
    ∀ k∈widths,cap<k := by
  have ht := (repeated_failure val batch r hr w h).2.1
  intro k hk
  by_cases hl : k≤cap
  · exact False.elim (complete_small k hk hl ht)
  · omega

#print axioms chosen_yes
#print axioms no_batch_valid
#print axioms first_valid
#print axioms repeated_failure
#print axioms timeout_width
end R2937
