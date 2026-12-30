import Std
namespace ATG.PrimePartition2980

-- Abstract exact divisor-coordinate certificate. The native formula's
-- decoder supplies the tuple; a block-union menu is completely checked.
theorem failed_no_extracts_split {W A : Type}
    (Val : W → Prop) (decode : W → List A)
    (blockUnion : A → Prop)
    (represented : W → Prop)
    (complete : ∀ w, Val w → (∀ a ∈ decode w, blockUnion a) → represented w)
    (none : ¬ ∃ w, Val w ∧ represented w)
    (w : W) (hw : Val w) : ¬ ∀ a ∈ decode w, blockUnion a := by
  intro h
  exact none ⟨w,hw,complete w hw h⟩

-- If the actual arithmetic split detector is sound on every missing block
-- factor, any valid challenge rejected by the quotient solver factors pq.
theorem split_witness {W A B : Type}
    (Val : W → Prop) (decode : W → List A) (inMenu : A → Bool)
    (extract : A → B) (factor : B → Prop)
    (missing : ∀ w, Val w → ∃ a ∈ decode w, inMenu a = false)
    (sound : ∀ w a, Val w → a ∈ decode w → inMenu a = false → factor (extract a))
    (w : W) (hw : Val w) : ∃ a ∈ decode w, factor (extract a) := by
  obtain ⟨a,ha,h⟩ := missing w hw
  exact ⟨a,ha,sound w a hw ha h⟩

-- One marked-code solver can answer genuine YES for represented block
-- tuples, or NO for unsuccessful candidate strings; only true omitted
-- witnesses force a failure.
theorem no_failure_if_no_split {W : Type}
    (Val represented : W → Prop)
    (noRep : ¬ ∃ w, Val w ∧ represented w)
    (w : W) (h : Val w → represented w) : ¬ Val w := by
  intro hw
  exact noRep ⟨w,hw,h hw⟩

-- Elementary exact product partition for fixture N=105, hidden pq=15,
-- known block7. Every divisor absent from block unions leaks p or q.
theorem concrete_split (a : Nat) :
    a ∈ [1,3,5,7,15,21,35,105] → a ∉ [1,7,15,105] →
    Nat.gcd a 15 = 3 ∨ Nat.gcd a 15 = 5 := by
  intro ha hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with h|h|h|h|h|h|h|h <;> subst a <;> first | exact False.elim (hb (by decide)) | decide

#print axioms failed_no_extracts_split
#print axioms split_witness
#print axioms no_failure_if_no_split
#print axioms concrete_split
end ATG.PrimePartition2980
