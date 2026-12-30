import Std

theorem forbidden_single_selector {L : Type} (literalTrue : L → Prop)
    (someTrue : ∃ l, literalTrue l)
    (allFalse : ∀ l, ¬ literalTrue l) : False := by
  obtain ⟨l,hl⟩ := someTrue
  exact allFalse l hl

theorem both_certificate_directions {G H PG PH : Type}
    (compile : G → H) (proofG : G → PG → Prop) (proofH : H → PH → Prop)
    (lift : ∀ g p, proofG g p → ∃ q, proofH (compile g) q)
    (restrict : ∀ g q, proofH (compile g) q → ∃ p, proofG g p) :
    ∀ g, (∃ p, proofG g p) ↔ ∃ q, proofH (compile g) q := by
  intro g
  constructor
  · intro ⟨p,hp⟩
    exact lift g p hp
  · intro ⟨q,hq⟩
    exact restrict g q hq

theorem finite_answer_refutes_unknown (bank valid proof : Prop)
    (complete : ¬ bank ∨ valid ∨ proof)
    (hb : bank) (hv : ¬ valid) (hp : ¬ proof) : False := by
  rcases complete with hn | h | h
  · exact hn hb
  · exact hv h
  · exact hp h

theorem dichotomy_exists (a : Prop) {S : Type} (independent : S → Prop)
    (easy : a → ∃ s, independent s)
    (hard : ¬a → ∃ s, independent s) :
    ∃ s, independent s := by
  classical
  by_cases h : a
  · exact easy h
  · exact hard h

#print axioms forbidden_single_selector
#print axioms both_certificate_directions
#print axioms finite_answer_refutes_unknown
#print axioms dichotomy_exists
