import PowerCutProof
import BoundedCanonicalTransfer

/-! Genuine standard canonical finite-string model, and the other
direction of the exact PowerSentence independence in the checked V0 calculus. -/
namespace ATG.StandardV0
open ATG.TwoSorted FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.PowerCut
noncomputable section

def stdCanonical : Model where
  Num := Nat
  Str := { l : List Bool // Canon l }
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  le := Nat.le
  length := fun l => l.val.length
  bit := fun n s => rawBit n s.val

def stdInclusion : InitialEmbedding stdCanonical stdModel where
  num := id
  str := Subtype.val
  num_injective := fun {_ _} h => h
  str_injective := fun {_ _} h => Subtype.ext h
  map_zero := rfl
  map_one := rfl
  map_add := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  map_length := fun _ => rfl
  map_le := fun _ _ => Iff.rfl
  map_bit := fun _ _ => Iff.rfl
  num_initial := fun _ y _ => ⟨y,rfl⟩

theorem std_absoluteness (p : Formula) (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Eval stdCanonical n s p ↔ Eval stdModel (stdInclusion.nImage n) (stdInclusion.sImage s) p :=
  stdInclusion.bounded_absoluteness p n s

theorem std_number_axioms (p : Formula) (h : p ∈ Basic.axioms) :
    UniversalTruth stdCanonical p :=
  universal_descent stdInclusion p (Basic.number_axioms_standard p h)

theorem std_L1 : UniversalTruth stdCanonical Basic.L1 := by
  intro n s h
  exact Nat.lt_iff_le_and_ne.mp (rawBit_lt h)

theorem std_L2 : UniversalTruth stdCanonical Basic.L2 := by
  intro n s h
  change (show Nat from n 0) + 1 = (s 0).val.length at h
  have hne : (s 0).val ≠ [] := by intro hh; simp [hh] at h
  have hh := last_bit_of_canon (s 0).val (s 0).property hne
  change rawBit (n 0) (s 0).val
  have he : (s 0).val.length-1 = (show Nat from n 0) := by omega
  rwa [he] at hh

theorem std_SE : UniversalTruth stdCanonical Basic.SE := by
  intro n s h
  change ((s 0).val.length = (s 1).val.length ∧
    ∀ a : Nat, a ≤ (s 0).val.length →
      (a ≤ (s 0).val.length ∧ a ≠ (s 0).val.length) →
      ((rawBit a (s 0).val → rawBit a (s 1).val) ∧
      (rawBit a (s 1).val → rawBit a (s 0).val))) at h
  change s 0 = s 1
  apply Subtype.ext
  apply canon_ext (s 0).property (s 1).property
  intro i
  constructor
  · intro hi
    have hb := Nat.lt_iff_le_and_ne.mp (rawBit_lt hi)
    exact (h.2 i hb.1 hb).1 hi
  · intro hi
    have hb := Nat.lt_iff_le_and_ne.mp (rawBit_lt hi)
    rw [← h.1] at hb
    exact (h.2 i hb.1 hb).2 hi

theorem std_basic (p : Formula) (h : p ∈ Basic.allAxioms) :
    UniversalTruth stdCanonical p := by
  simp only [Basic.allAxioms,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with h | rfl | rfl | rfl
  · exact std_number_axioms p h
  · exact std_L1
  · exact std_L2
  · exact std_SE

theorem std_comprehension : V0.Comprehension stdCanonical := by
  intro p n s b
  let nr : NR := fun j _ => n j
  let sr : SR := fun j _ => (s j).val
  let raw := compSeq p nr sr (fun _ => b) 0
  let t : stdCanonical.Str := ⟨trim raw,trim_canon raw⟩
  refine ⟨t,?_ ,?_⟩
  · change (trim raw).length ≤ b
    exact (trim_length raw).trans (le_of_eq (compSeq_length p nr sr _ 0))
  · intro j hj
    change rawBit j (trim raw) ↔ Eval stdCanonical (push j n) s p
    rw [trim_bit]
    have h := compSeq_bit p nr sr (fun _ => b) 0 j
    change rawBit j raw ↔ (show Nat from j) < (show Nat from b) ∧
      Eval stdModel (push j (stdInclusion.nImage n)) (stdInclusion.sImage s) p at h
    rw [h]
    have he := (std_absoluteness p (push j n) s).symm
    rw [stdInclusion.push_image] at he
    change Eval stdModel (push j (stdInclusion.nImage n)) (stdInclusion.sImage s) p ↔ _ at he
    rw [he]
    exact ⟨fun h => h.2,fun h => ⟨Nat.lt_iff_le_and_ne.mpr hj,h⟩⟩

theorem std_satisfies_V0 : Satisfies stdCanonical V0.Axiom := by
  apply V0.satisfies_base
  · rw [exact_basic_schema]
    exact std_basic
  · exact std_comprehension

theorem canonical_standard_power_sentence (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s PowerSentence := by
  intro b k hb
  change (1 : Nat) ≤ (show Nat from b) at hb
  obtain ⟨m,X,hc,h⟩ := standard_power_witness k b hb
  let t : stdCanonical.Str := ⟨X,hc⟩
  refine ⟨m,t,?_⟩
  apply (std_absoluteness powerCheck (push m (push k (push b n))) (push t s)).mpr
  apply (formula_local (M:=stdModel) powerCheck powerCheck_scope
    (n:=fun j => if j=0 then m else if j=1 then k else b)
    (n':=stdInclusion.nImage (push m (push k (push b n))))
    (s:=fun _ => X) (s':=stdInclusion.sImage (push t s)) ?_ ?_).mp h
  · intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ i => cases i with | zero => rfl | succ i => omega
  · intro i hi; cases i with | zero => rfl | succ i => omega

theorem power_sentence_neg_unprovable : ¬ Provable V0.Axiom (.not PowerSentence) := by
  let n : NEnv stdCanonical := fun _ => stdCanonical.zero
  let s : SEnv stdCanonical := fun _ => ⟨[],Or.inl rfl⟩
  exact countermodel_nonproof stdCanonical std_satisfies_V0 n s
    (fun hn => hn (canonical_standard_power_sentence n s))

theorem PowerSentence_independent :
    ¬ Provable V0.Axiom PowerSentence ∧ ¬ Provable V0.Axiom (.not PowerSentence) :=
  ⟨power_sentence_unprovable,power_sentence_neg_unprovable⟩

#print axioms std_absoluteness
#print axioms std_number_axioms
#print axioms std_L1
#print axioms std_L2
#print axioms std_SE
#print axioms std_basic
#print axioms std_comprehension
#print axioms std_satisfies_V0
#print axioms canonical_standard_power_sentence
#print axioms power_sentence_neg_unprovable
#print axioms PowerSentence_independent
end
end ATG.StandardV0
