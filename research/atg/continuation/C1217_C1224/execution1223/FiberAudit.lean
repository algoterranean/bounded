import Std
set_option autoImplicit false
namespace Execution1223
abbrev Word := List Bool

-- C1161's literal open-matrix YES branch permits any separate valid assignment.
def Q {F W R : Type} (Term : F → R → Prop) (Yes : R → Prop)
  (Val : F → W → Prop) (f : F) (candidate a : W) (record : R) : Prop :=
  Term f record ∧ ((Yes record ∧ Val f a) ∨ (¬ Yes record ∧ ¬ Val f candidate))

theorem known_candidate_forces_yes {F W R : Type} {Term : F → R → Prop}
  {Yes : R → Prop} {Val : F → W → Prop} {f : F} {candidate a : W} {record : R}
  (h : Q Term Yes Val f candidate a record) (v : Val f candidate) : Yes record := by
  rcases h.2 with h | h
  · exact h.1
  · exact False.elim (h.2 v)

theorem yes_reply_all_valid_assignments {F W R : Type} {Term : F → R → Prop}
  {Yes : R → Prop} {Val : F → W → Prop} {f : F} {candidate a : W} {record : R}
  (hterm : Term f record) (hy : Yes record) (v : Val f a) :
  Q Term Yes Val f candidate a record := ⟨hterm, Or.inl ⟨hy,v⟩⟩

-- Exactly the one-clause semantic verifier with a positive and negative
-- occurrence of the same (zero-based) index, as in PaperII.lean.
def litTrue (a : Word) (i : Nat) (positive : Bool) : Bool :=
  match a[i]? with | none => false | some b => b == positive

def tautVerify (a : Word) (i : Nat) : Bool :=
  (a.length == i+1) && (litTrue a i true || litTrue a i false)

theorem every_exact_width_assignment_verifies (a : Word) (i : Nat)
    (h : a.length = i+1) : tautVerify a i = true := by
  have hi : i < a.length := by omega
  cases hb : a[i] <;> simp [tautVerify,litTrue,h,hb]

-- The literal bit prefix uses unary lengths and keeps both marked strings.
def pairPrefix (f w : Word) : Word :=
  List.replicate f.length true ++ [false] ++ f ++
  List.replicate w.length true ++ [false] ++ w

theorem pairPrefix_length (f w : Word) :
    (pairPrefix f w).length = 2*(f.length+w.length)+2 := by
  simp [pairPrefix]
  omega

def padPair (f w : Word) (M : Nat) : Word :=
  pairPrefix f w ++ List.replicate (M-(pairPrefix f w).length) false

theorem padPair_exact_capacity (f w : Word) (M : Nat)
    (hw : w.length ≤ f.length) (hM : 4*f.length+2 ≤ M) :
    (padPair f w M).length = M := by
  simp [padPair,pairPrefix_length]
  omega

-- If any valid witness of a bounded key can be encoded as a legitimate
-- separate YES reply and decoded as a third query, its entire witness set
-- is necessarily contained in an all-valid-prefix outer cover.
theorem all_prefix_cover_contains_every_witness
    {F W H A : Type} (Val : F → W → Prop) (BoundedKey : F → Prop)
    (ValidPrefix : H → Prop) (Candidate : H → F → W → Prop)
    (Cover : F → W → Prop) (LegalLargeAssignment : A → Prop)
    (Encode : F → W → A) (ReplyPrefix : A → H)
    (henc : ∀ f w, BoundedKey f → Val f w → LegalLargeAssignment (Encode f w))
    (hpre : ∀ a, LegalLargeAssignment a → ValidPrefix (ReplyPrefix a))
    (hdec : ∀ f w, BoundedKey f → Val f w → Candidate (ReplyPrefix (Encode f w)) f w)
    (hcov : ∀ h f w, ValidPrefix h → Candidate h f w → Val f w → Cover f w)
    {f : F} {w : W} (hb : BoundedKey f) (hv : Val f w) : Cover f w :=
  hcov _ _ _ (hpre _ (henc _ _ hb hv)) (hdec _ _ hb hv) hv

-- Checking only a hit in the canonical valid-prefix candidate fiber suffices.
theorem canonical_hit_rules_out_negative_reversal
    {F W H : Type} (Val : F → W → Prop) (Canonical : H → Prop)
    (Candidate : H → F → W → Prop) (SearchHit : F → Prop)
    (hhit : ∀ f, (∃ h w, Canonical h ∧ Candidate h f w ∧ Val f w) → SearchHit f)
    {h : H} {f : F} {w : W} (hc : Canonical h) (hq : Candidate h f w)
    (hno : ¬ SearchHit f) : ¬ Val f w := by
  intro hv
  exact hno (hhit f ⟨h,w,hc,hq,hv⟩)
#print axioms known_candidate_forces_yes
#print axioms yes_reply_all_valid_assignments
#print axioms every_exact_width_assignment_verifies
#print axioms pairPrefix_length
#print axioms padPair_exact_capacity
#print axioms all_prefix_cover_contains_every_witness
#print axioms canonical_hit_rules_out_negative_reversal
end Execution1223
