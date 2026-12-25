import PNP.Intuitionistic.ArithmeticSyntax

/-! Ordinary modified realizability over the concrete closed-term domain H.
In particular, implication has no classical-truth conjunct. The local logical
rules and the negation/consistency interface are checked here. `Deduction`
proves global logical soundness with uniform nonlogical-axiom realizers as
its premise. The complete IPV/IS^1_2 arithmetic instantiation remains open.
-/
namespace PNP.Intuitionistic

def Realizes : (A : Formula) → NEnv → A.rty.Val → Prop
  | .eq s t, ρ, _ => s.eval ρ = t.eval ρ
  | .le s t, ρ, _ => s.eval ρ ≤ t.eval ρ
  | .conj A B, ρ, r => Realizes A ρ r.1 ∧ Realizes B ρ r.2
  | .disj A B, ρ, r =>
      (r.1 = 0 ∧ Realizes A ρ r.2.1) ∨ (r.1 ≠ 0 ∧ Realizes B ρ r.2.2)
  | .imp A B, ρ, r => ∀ s : H A.rty, Realizes A ρ s.val → Realizes B ρ (r s.val)
  | .all v A, ρ, r => ∀ n, Realizes A (ρ.set v n) (r n)
  | .ex v A, ρ, r => Realizes A (ρ.set v r.1) r.2

def Realizable (A : Formula) (ρ : NEnv) : Prop := ∃ r : H A.rty, Realizes A ρ r.val

theorem not_realizable_bot (ρ : NEnv) : ¬ Realizable Formula.bot ρ := by
  rintro ⟨r, h⟩
  exact Nat.noConfusion h

theorem realizes_neg_iff (A : Formula) (ρ : NEnv) (r : H A.neg.rty) :
    Realizes A.neg ρ r.val ↔ ¬ Realizable A ρ := by
  constructor
  · intro h ⟨s, hs⟩
    exact Nat.noConfusion (h s hs)
  · intro h s hs
    exact (h ⟨s, hs⟩).elim

theorem realizable_neg_iff (A : Formula) (ρ : NEnv) :
    Realizable A.neg ρ ↔ ¬ Realizable A ρ := by
  constructor
  · rintro ⟨r, hr⟩
    exact (realizes_neg_iff A ρ r).mp hr
  · intro h
    exact ⟨H.const H.unit, (realizes_neg_iff A ρ _).mpr h⟩

theorem not_realizable_double_neg (A : Formula) (ρ : NEnv)
    (h : ¬ Realizable A ρ) : ¬ Realizable A.neg.neg ρ := by
  intro hh
  exact (realizable_neg_iff A.neg ρ).mp hh ((realizable_neg_iff A ρ).mpr h)

theorem conj_intro {A B : Formula} {ρ : NEnv} (r : H A.rty) (s : H B.rty)
    (hr : Realizes A ρ r.val) (hs : Realizes B ρ s.val) :
    Realizes (.conj A B) ρ (r.pair s).val := ⟨hr, hs⟩

theorem conj_left {A B : Formula} {ρ : NEnv} (r : H (Formula.conj A B).rty)
    (h : Realizes (.conj A B) ρ r.val) : Realizes A ρ r.fst.val := h.1

theorem conj_right {A B : Formula} {ρ : NEnv} (r : H (Formula.conj A B).rty)
    (h : Realizes (.conj A B) ρ r.val) : Realizes B ρ r.snd.val := h.2

theorem imp_intro {A B : Formula} {ρ : NEnv} (body : Term [A.rty] B.rty)
    (h : ∀ r : H A.rty, Realizes A ρ r.val →
      Realizes B ρ (body.eval (Env.nil.cons r.val))) :
    Realizes (.imp A B) ρ (H.ofTerm (.lam body)).val := h

theorem imp_elim {A B : Formula} {ρ : NEnv} (f : H (Formula.imp A B).rty) (r : H A.rty)
    (hf : Realizes (.imp A B) ρ f.val) (hr : Realizes A ρ r.val) :
    Realizes B ρ (f.app r).val := hf r hr

theorem disj_left {A B : Formula} {ρ : NEnv} (r : H A.rty)
    (h : Realizes A ρ r.val) :
    Realizes (.disj A B) ρ ((H.num 0).pair (r.pair (H.default B.rty))).val :=
  Or.inl ⟨rfl, h⟩

theorem disj_right {A B : Formula} {ρ : NEnv} (r : H B.rty)
    (h : Realizes B ρ r.val) :
    Realizes (.disj A B) ρ ((H.num 1).pair ((H.default A.rty).pair r)).val :=
  Or.inr ⟨by change (1 : Nat) ≠ 0; decide, h⟩

theorem disj_elim {A B C : Formula} {ρ : NEnv} (r : H (Formula.disj A B).rty)
    (f : H (Formula.imp A C).rty) (g : H (Formula.imp B C).rty)
    (hr : Realizes (.disj A B) ρ r.val)
    (hf : Realizes (.imp A C) ρ f.val) (hg : Realizes (.imp B C) ρ g.val) :
    Realizes C ρ (H.cond r.val.1 (f.app r.snd.fst) (g.app r.snd.snd)).val := by
  rcases hr with ⟨hz, ha⟩ | ⟨hz, hb⟩
  · simpa only [H.cond, hz, if_pos] using hf r.snd.fst ha
  · simpa only [H.cond, hz, if_false] using hg r.snd.snd hb

theorem all_intro {A : Formula} {ρ : NEnv} (v : Nat) (body : Term [.nat] A.rty)
    (h : ∀ n, Realizes A (ρ.set v n) (body.eval (Env.nil.cons n))) :
    Realizes (.all v A) ρ (H.ofTerm (.lam body)).val := h

theorem all_elim {A : Formula} {ρ : NEnv} (v n : Nat) (f : H (Formula.all v A).rty)
    (h : Realizes (.all v A) ρ f.val) :
    Realizes A (ρ.set v n) (f.app (H.num n)).val := h n

theorem ex_intro {A : Formula} {ρ : NEnv} (v n : Nat) (r : H A.rty)
    (h : Realizes A (ρ.set v n) r.val) :
    Realizes (.ex v A) ρ ((H.num n).pair r).val := h

theorem ex_elim {A C : Formula} {ρ : NEnv} (v : Nat) (r : H (Formula.ex v A).rty)
    (f : H (.arr .nat (.arr A.rty C.rty)))
    (hr : Realizes (.ex v A) ρ r.val)
    (hf : ∀ n (s : H A.rty), Realizes A (ρ.set v n) s.val →
      Realizes C ρ ((f.app (H.num n)).app s).val) :
    Realizes C ρ ((f.app r.fst).app r.snd).val := hf r.val.1 r.snd hr

theorem realizable_ex_iff (A : Formula) (ρ : NEnv) (v : Nat) :
    Realizable (.ex v A) ρ ↔ ∃ n, Realizable A (ρ.set v n) := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.val.1, r.snd, hr⟩
  · rintro ⟨n, r, hr⟩
    exact ⟨(H.num n).pair r, hr⟩

/-- Soundness is an explicit remaining obligation for a chosen calculus.
This definition neither postulates soundness nor identifies a calculus with IS^1_2. -/
def DerivationSound (D : List Formula → Formula → Prop) (ρ : NEnv) : Prop :=
  ∀ Γ A, (∀ B, B ∈ Γ → Realizable B ρ) → D Γ A → Realizable A ρ

theorem neg_extension_consistent (D : List Formula → Formula → Prop) (ρ : NEnv)
    (sound : DerivationSound D ρ) (A : Formula) (noRealizer : ¬ Realizable A ρ) :
    ¬ D [A.neg] Formula.bot := by
  intro h
  apply not_realizable_bot ρ
  apply sound [A.neg] Formula.bot _ h
  intro B hB
  have he : B = A.neg := by simpa using hB
  subst B
  exact (realizable_neg_iff A ρ).mpr noRealizer

end PNP.Intuitionistic
