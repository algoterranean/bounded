import EFNative2545

namespace Padding2619
open EFNative2545

/-- Exact fixed tautological filler; padding uses no fresh extension names. -/
def filler (k : Nat) : Form :=
  match k with
  | 0 => .top
  | n+1 => .conj .top (filler n)

def pad (F : Form) (k : Nat) : Form := .conj F (filler k)

theorem filler_true (v : Nat → Bool) (k : Nat) : ev v (filler k)=true := by
  induction k with
  | zero => rfl
  | succ k ih => simp [filler,ev,ih]

theorem pad_eval (v : Nat → Bool) (F : Form) (k : Nat) :
    ev v (pad F k)=ev v F := by
  simp [pad,ev,filler_true]

/-- Use exactly R2545's rule 1 (conjunction elimination axiom)
and 8 (modus ponens) to append the original target to the decoded proof.
No hypothetical proof-system simulation or new soundness rule. -/
theorem project_conj {base n : Nat} {db : List Form} (F G : Form)
    (hd : Derives base n db) (h : Form.conj F G ∈ db) :
    Derives base n (db ++ [Form.imp (.conj F G) F] ++ [F]) := by
  have hB := (derivation_preserves hd).1 _ h
  have hF : maxVar F ≤ n :=
    Nat.le_trans (Nat.le_max_left ..) hB
  let e : Nat → Form := fun j => if j=0 then F else G
  have he : instantiate e (rules[1]'(by decide)).2.2 =
      Form.imp (.conj F G) F := by rfl
  have hp : (rules[1]'(by decide)).2.1 = [] := rfl
  have hd' : Derives base n (db ++ [Form.imp (.conj F G) F]) := by
    rw [←he]
    apply Derives.rule hd 1 (by decide) e
    · rw [he]
      exact Nat.max_le.mpr ⟨hB,hF⟩
    · intro p hmem
      rw [hp] at hmem
      cases hmem
  let e' : Nat → Form := fun j => if j=0 then .conj F G else F
  have he' : instantiate e' (rules[8]'(by decide)).2.2 = F := by rfl
  have hp' : (rules[8]'(by decide)).2.1 =
      [Pat.slot 0,Pat.imp (Pat.slot 0) (Pat.slot 1)] := rfl
  rw [←he']
  apply Derives.rule hd' 8 (by decide) e'
  · rwa [he']
  · intro p hmem
    rw [hp'] at hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    rcases hmem with rfl|rfl
    · change Form.conj F G ∈ db ++ [Form.imp (.conj F G) F]
      exact List.mem_append_left _ h
    · change Form.imp (.conj F G) F ∈ db ++ [Form.imp (.conj F G) F]
      exact List.mem_append_right _ (by simp)

/-- Exact proof cap transfer: a bound on padded-proof projection suffices
for hard source to imply hard padded target at its actual Q cap. -/
theorem projection_hard {Fml Proof : Type} (P : Fml → Proof → Prop)
    (len : Proof → Nat) (f g : Fml) (B Q : Nat)
    (project : ∀ p,P g p → len p≤Q → ∃ q,P f q ∧ len q≤B)
    (hard : ∀ q,P f q → B<len q) :
    ∀ p,P g p → Q<len p := by
  intro p hp
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨q,hq,hb⟩ := project p hp h
  exact (Nat.not_lt_of_ge hb) (hard q hq)

/-- For cumulative hardness profile F, polynomial gaps between hard
lengths lower the exponent but do not prevent eventual hardness. -/
theorem cumulative_cover (F : Nat → Nat) (m l B : Nat)
    (mono : ∀ x y,x≤y → F x≤F y)
    (hlen : l≤m) (hard : B<F l) : B<F m :=
  Nat.lt_of_lt_of_le hard (mono _ _ hlen)

/-- Exact integer scale separation behind padding from polylogarithmic
source lengths to requested output length. -/
theorem cubic_margin (l C : Nat) (h : C<l) (hl : 0<l) :
    C*l*l < l*l*l :=
  Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right h hl) hl

theorem exponential_margin (l C : Nat) (h : C<l) (hl : 0<l) :
    (2:Nat)^(C*l*l) < 2^(l*l*l) :=
  Nat.pow_lt_pow_right (by decide) (cubic_margin l C h hl)

#print axioms cubic_margin
#print axioms exponential_margin
#print axioms filler_true
#print axioms pad_eval
#print axioms project_conj
#print axioms projection_hard
#print axioms cumulative_cover
end Padding2619
