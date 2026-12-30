import Std

namespace Growth2767

/-- Logical split: a paid witness implies a length witness, and a length
witness can be supplied to any unguarded witness. Explicit premise is the
actual exhaustive-correctness exclusion on short paid witnesses. -/
theorem paid_iff_growth {V F B : Type} (sizeV : V → Nat) (sizeF : F → Nat)
    (pay : B → Nat) (Fail : V → F → Prop)
    (pad : V → V)
    (short_excluded : ∀ v f b, sizeF f ≤ sizeV v → sizeF f ≤ pay b → ¬ Fail (pad v) f)
    (carrier : F → V) (hcarrier : ∀ f, sizeF f ≤ sizeV (carrier f)) :
    (∀ v, ∃ f b, sizeF f ≤ pay b ∧ Fail v f) ↔
    (∀ v, ∃ f, Fail v f) ∧ (∀ v, ∃ b, sizeV v ≤ pay b) := by
  constructor
  · intro h
    constructor
    · intro v; obtain ⟨f,b,_,hf⟩ := h v; exact ⟨f,hf⟩
    · intro v
      obtain ⟨f,b,hpay,hfail⟩ := h (pad v)
      refine ⟨b, ?_⟩
      by_cases hn : sizeV v ≤ pay b
      · exact hn
      · have hh : sizeF f ≤ sizeV v := by omega
        exact False.elim (short_excluded v f b hh hpay hfail)
  · intro h v
    obtain ⟨f,hf⟩ := h.1 v
    obtain ⟨b,hb⟩ := h.2 (carrier f)
    exact ⟨f,b,Nat.le_trans (hcarrier f) hb,hf⟩

/-- An ambient counterexample descends to an FP-closed collection if actual
witness/counterexample payment remains represented. This is a logic lemma,
not a full first-order structure serialization. -/
theorem failure_descends {F T W : Type} (legal : F → Prop)
    (good reject accept : F → T → Prop) (val : F → W → Prop)
    (inF : F → Prop) (inT : T → Prop) (inW : W → Prop)
    (dummy : W) (hd : inW dummy)
    (f : F) (hf : inF f) (hl : legal f)
    (wrong : ∀ t, ¬good f t ∨ (reject f t ∧ ∃ w, inW w ∧ val f w) ∨
                                  (accept f t ∧ ∀ z, ¬ val f z)) :
    ∃ f, inF f ∧ legal f ∧ ∀ t, inT t → ∃ w, inW w ∧ ∀ z, inW z →
      ¬good f t ∨ (reject f t ∧ val f w) ∨ (accept f t ∧ ¬ val f z) := by
  refine ⟨f,hf,hl,?_⟩
  intro t ht
  rcases wrong t with hn|hr|ha
  · exact ⟨dummy,hd,fun _ _ => Or.inl hn⟩
  · obtain ⟨w,hw,hv⟩ := hr.2
    exact ⟨w,hw,fun _ _ => Or.inr (Or.inl ⟨hr.1,hv⟩)⟩
  · exact ⟨dummy,hd,fun z _ => Or.inr (Or.inr ⟨ha.1,ha.2 z⟩)⟩

/-- Numerical cap at short length is large enough for actual exponential
exhaustion, no padded-clock certificate is needed. -/
theorem padded_degree_pays (n v c : Nat) (h : n ≤ v) :
    2^(c*(n+1)) ≤ (n+2)^(c*(v+2)+1) := by
  have he : n+1 ≤ v+2 := by omega
  have hh := Nat.mul_le_mul_left c he
  calc
    _ ≤ 2^(c*(v+2)+1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

#print axioms paid_iff_growth
#print axioms failure_descends
#print axioms padded_degree_pays
end Growth2767
