import Lean
namespace RefuterProofGate1136

-- Abstract interface of a legal native tag: decode(tag x) = some x.
-- Its explicit row compiler is tested independently against C1130.
def safe {E X : Type} (decode : E → Option X) (Q : X → Bool) (e : E) : Bool :=
  match decode e with
  | none => true
  | some x => Q x

def guarded {E X Z : Type} (decode : E → Option X) (Q : X → Bool)
    (f : E → Z) (invalid : Z) (e : E) : Z :=
  if safe decode Q e then f e else invalid

def Correct {E Z : Type} (R : E → Z → Prop) (f : E → Z) :=
  ∀ e, R e (f e)

theorem safe_tag {E X : Type} (tag : X → E) (decode : E → Option X)
    (Q : X → Bool) (h : ∀ x, decode (tag x) = some x) (x : X) :
    safe decode Q (tag x) = Q x := by simp [safe,h]

theorem tag_injective {E X : Type} (tag : X → E) (decode : E → Option X)
    (h : ∀ x, decode (tag x) = some x) : Function.Injective tag := by
  intro a b he
  have hh := congrArg decode he
  simpa [h] using hh

theorem safe_of_truth {E X : Type} (decode : E → Option X) (Q : X → Bool)
    (hQ : ∀ x, Q x = true) (e : E) : safe decode Q e = true := by
  unfold safe
  cases h : decode e with
  | none => rfl
  | some x => exact hQ x

theorem guarded_extensional {E X Z : Type} (decode : E → Option X)
    (Q : X → Bool) (f : E → Z) (invalid : Z)
    (hQ : ∀ x, Q x = true) : guarded decode Q f invalid = f := by
  funext e
  simp [guarded,safe_of_truth decode Q hQ e]

theorem guarded_tag_reflects {E X Z : Type} (tag : X → E)
    (decode : E → Option X) (Q : X → Bool) (f : E → Z)
    (R : E → Z → Prop) (invalid : Z)
    (hdecode : ∀ x, decode (tag x) = some x)
    (hinvalid : ∀ x, ¬ R (tag x) invalid) (x : X)
    (hg : R (tag x) (guarded decode Q f invalid (tag x))) :
    Q x = true := by
  cases hQ : Q x with
  | true => rfl
  | false =>
    have hz : guarded decode Q f invalid (tag x) = invalid := by
      simp [guarded,safe_tag tag decode Q hdecode x,hQ]
    rw [hz] at hg
    exact False.elim (hinvalid x hg)

theorem guarded_correct_iff {E X Z : Type} (tag : X → E)
    (decode : E → Option X) (Q : X → Bool) (f : E → Z)
    (R : E → Z → Prop) (invalid : Z)
    (hdecode : ∀ x, decode (tag x) = some x)
    (hinvalid : ∀ x, ¬ R (tag x) invalid) :
    Correct R (guarded decode Q f invalid) ↔
    Correct R f ∧ ∀ x, Q x = true := by
  constructor
  · intro hg
    have hQ : ∀ x, Q x = true := fun x =>
      guarded_tag_reflects tag decode Q f R invalid hdecode hinvalid x (hg (tag x))
    have heq := guarded_extensional decode Q f invalid hQ
    rw [heq] at hg
    exact ⟨hg,hQ⟩
  · intro ⟨hf,hQ⟩
    rw [guarded_extensional decode Q f invalid hQ]
    exact hf

theorem guarded_correct_at_tag_iff {E X Z : Type} (tag : X → E)
    (decode : E → Option X) (Q : X → Bool) (f : E → Z)
    (R : E → Z → Prop) (invalid : Z)
    (hdecode : ∀ x, decode (tag x) = some x)
    (hinvalid : ∀ x, ¬ R (tag x) invalid)
    (x : X) (hf : R (tag x) (f (tag x))) :
    R (tag x) (guarded decode Q f invalid (tag x)) ↔ Q x = true := by
  constructor
  · exact guarded_tag_reflects tag decode Q f R invalid hdecode hinvalid x
  · intro hx
    simpa [guarded,safe_tag tag decode Q hdecode x,hx] using hf

-- Q may be an arbitrary soundness instance of an external proof system.
theorem guarded_reflects_soundness {E P A Z : Type}
    (tag : P × A → E) (decode : E → Option (P × A))
    (legalProof : P → Bool) (conclusionTrue : P → A → Bool)
    (f : E → Z) (R : E → Z → Prop) (invalid : Z)
    (hdecode : ∀ x, decode (tag x) = some x)
    (hinvalid : ∀ x, ¬ R (tag x) invalid)
    (hc : Correct R (guarded decode
      (fun x => !legalProof x.1 || conclusionTrue x.1 x.2) f invalid))
    (p : P) (a : A) (hp : legalProof p = true) :
    conclusionTrue p a = true := by
  have h := guarded_tag_reflects tag decode
    (fun x => !legalProof x.1 || conclusionTrue x.1 x.2)
    f R invalid hdecode hinvalid (p,a) (hc (tag (p,a)))
  simpa [hp] using h

-- Abstract canonical quantified formula semantics.
def BoundedTotal {E Z : Type} (R : E → Z → Prop)
    (eLen : E → Nat) (zLen : Z → Nat) (p : Nat → Nat) (n : Nat) :=
  ∀ e, eLen e ≤ n → ∃ z, zLen z ≤ p n ∧ R e z

theorem bound_monotone {E Z : Type} (R : E → Z → Prop)
    (eLen : E → Nat) (zLen : Z → Nat) (p q : Nat → Nat) (n : Nat)
    (hpq : p n ≤ q n) (h : BoundedTotal R eLen zLen p n) :
    BoundedTotal R eLen zLen q n := by
  intro e he
  obtain ⟨z,hz,hr⟩ := h e he
  exact ⟨z,Nat.le_trans hz hpq,hr⟩

theorem selector_gives_total {E Z : Type} (R : E → Z → Prop)
    (eLen : E → Nat) (zLen : Z → Nat) (p : Nat → Nat)
    (n : Nat) (f : E → Z)
    (hsize : ∀ e, eLen e ≤ n → zLen (f e) ≤ p n)
    (hsound : ∀ e, eLen e ≤ n → R e (f e)) :
    BoundedTotal R eLen zLen p n := by
  intro e he
  exact ⟨f e,hsize e he,hsound e he⟩

theorem total_all_lengths {E Z : Type} (R : E → Z → Prop)
    (eLen : E → Nat) (zLen : Z → Nat) (p : Nat → Nat)
    (h : ∀ n, BoundedTotal R eLen zLen p n) :
    ∀ e, ∃ z, R e z := by
  intro e
  obtain ⟨z,_,hz⟩ := h (eLen e) e (Nat.le_refl _)
  exact ⟨z,hz⟩

-- Formalises the logical version of sound extraction from a proof object;
-- Cook/Nguyen's polynomial extraction and arithmetic reflection
-- are external theorems, not consequences of this abstract implication.
theorem proof_certificate_selector {E Z P : Type} (R : E → Z → Prop)
    (valid : Nat → P → Prop) (eLen : E → Nat)
    (gen : Nat → P) (extract : P → E → Z)
    (hgen : ∀ n, valid n (gen n))
    (hextract : ∀ n pr e, valid n pr → eLen e ≤ n → R e (extract pr e)) :
    Correct R (fun e => extract (gen (eLen e)) e) := by
  intro e
  exact hextract _ _ _ (hgen _) (Nat.le_refl _)

-- Native tag states: all rows of state 0 enter rejecting terminal q+1.
-- The remaining states are unreachable; their output actions encode x.
def q (x : List Bool) := x.length+1

def tagRow (x : List Bool) (state : Nat) : Nat × Nat :=
  (q x+1, if state=0 then 0 else
    if x[state-1]?.getD false then 2 else 1)

theorem tag_initial_reject (x : List Bool) :
    (tagRow x 0).1 = q x+1 ∧ (tagRow x 0).2 = 0 := by simp [tagRow]

theorem tag_output_legal (x : List Bool) (z : Nat) :
    (tagRow x z).2 ≤ 2 := by unfold tagRow; split <;> simp; split <;> decide

theorem tag_payload (x : List Bool) (i : Nat) (h : i < x.length) :
    (tagRow x (i+1)).2 = if x[i] then 2 else 1 := by
  simp [tagRow,List.getElem?_eq_getElem h]

theorem tag_code_size (n w : Nat) :
    (n+1)+2+36*(n+1)*(w+12) ≤ 50*(n+2)*(w+13) := by
  have h : 36*(n+1)*(w+12) ≤ 36*(n+2)*(w+13) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : n+2 ≤ (n+2)*(w+13) := by
    have h3 := Nat.mul_le_mul_left (n+2) (show 1≤w+13 by omega)
    simpa using h3
  have h3:36*(n+2)*(w+13)=36*((n+2)*(w+13)):=by ac_rfl
  have h4:50*(n+2)*(w+13)=50*((n+2)*(w+13)):=by ac_rfl
  rw [h3] at h
  rw [h4]
  omega

#print axioms safe_tag
#print axioms tag_injective
#print axioms safe_of_truth
#print axioms guarded_extensional
#print axioms guarded_tag_reflects
#print axioms guarded_correct_iff
#print axioms guarded_correct_at_tag_iff
#print axioms guarded_reflects_soundness
#print axioms bound_monotone
#print axioms selector_gives_total
#print axioms total_all_lengths
#print axioms proof_certificate_selector
#print axioms tag_initial_reject
#print axioms tag_output_legal
#print axioms tag_payload
#print axioms tag_code_size
end RefuterProofGate1136
