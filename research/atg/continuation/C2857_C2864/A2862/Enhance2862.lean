import PaperII
namespace ATG.PaperII.Enhance2862

/-- Historical marked raw formula; no synthetic satisfaction predicate. -/
def Unsat (F : Word) : Prop := ∀ w, RawParser.verify F w = false

/-- A certificate of failure of a SAT-preserved property is sound as an
unsatisfiability certificate. This is the exact polarity in GJK. -/
theorem fail_cert {C : Type} {F : Word} (bad : Word → C → Bool)
    (hs : ∀ w, RawParser.verify F w = true → ∀ c, bad F c = false)
    (c : C) (hc : bad F c = true) : Unsat F := by
  intro w
  cases h : RawParser.verify F w with
  | false => rfl
  | true => rw [hs w h c] at hc; contradiction

/-- The enhancement uses short proof witnesses of property failure, not
witnesses of property success. -/
theorem no_small_failure {C : Type} (F : Word) (bad : Word → C → Bool)
    (pay : C → Nat) (limit : Nat)
    (hard : ∀ c, bad F c = true → limit < pay c) :
    ∀ c, pay c ≤ limit → bad F c = false := by
  intro c h
  cases he : bad F c with
  | false => rfl
  | true => have := hard c he; omega

/-- A proof-producing theory extension cannot preserve subscale proof sizes
on a uniformly hard family; external compiler/size hypotheses explicit. -/
theorem hard_family_transfer {Proof : Type} {Idx : Type}
    (G : Idx → Word) (accept : Word → Proof → Bool) (cost : Proof → Nat)
    (limit : Idx → Nat) (i : Idx)
    (hard : ∀ i p, accept (G i) p = true → limit i < cost p) :
    ¬ (∃ emit : Idx → Proof, ∀ i, accept (G i) (emit i)=true ∧ cost (emit i)≤limit i) := by
  rintro ⟨emit, he⟩
  have h := he i
  exact (Nat.not_lt_of_ge h.2) (hard i (emit i) h.1)

/-- A tagged common proof system transfers a single hard instance to each
constituent with exact charged tag overhead; no common uniform extractor. -/
theorem tagged_hard {R P : Type} (F : Word)
    (accept : R → Word → P → Bool) (cost : P → Nat)
    (overhead limit : Nat) (hcap : overhead ≤ limit)
    (hard : ∀ r p, accept r F p = true → limit < cost p + overhead) :
    ∀ r p, accept r F p = true → limit - overhead < cost p := by
  intro r p h
  have h' := hard r p h
  omega

/-- A failing local reply does not imply raw UNSAT when a genuine satisfying
assignment exists: the required SAT-preservation would already be false. -/
theorem failure_wrong_polarity {C : Type} (F : Word)
    (bad : Word → C → Bool) (w : Word) (c : C)
    (hv : RawParser.verify F w = true) (hb : bad F c = true) :
    ¬ (∀ w', RawParser.verify F w' = true → ∀ c', bad F c' = false) := by
  intro hs
  rw [hs w hv c] at hb
  contradiction

#print axioms fail_cert
#print axioms no_small_failure
#print axioms hard_family_transfer
#print axioms tagged_hard
#print axioms failure_wrong_polarity
end ATG.PaperII.Enhance2862
