import PNP.Intuitionistic.ArithmeticSubstitution

/-! Intuitionistic first-order deduction with syntactic eigenvariable and
substitution conditions. The logical soundness proof extracts actual terms.
Nonlogical arithmetic axioms are a parameter: identifying and realizing the
IS^1_2 schemes is a separate obligation, not part of the definition of proof.
-/
namespace PNP.Intuitionistic

def Term.cast {Γ : List Ty} {a b : Ty} (h : a = b) (t : Term Γ a) : Term Γ b := h ▸ t

@[simp] theorem Term.eval_cast {Γ : List Ty} {a b : Ty} (h : a = b)
    (t : Term Γ a) (ρ : Env Γ) :
    (t.cast h).eval ρ = _root_.cast (congrArg Ty.Val h) (t.eval ρ) := by cases h; rfl

@[simp] theorem H.val_cast {a b : Ty} (h : a = b) (r : H a) :
    (r.cast h).val = _root_.cast (congrArg Ty.Val h) r.val := by cases h; rfl

@[simp] theorem H.cast_symm {a b : Ty} (h : a = b) (r : H a) :
    (r.cast h).cast h.symm = r := by cases h; rfl

def Term.closed {Γ : List Ty} (t : Term [] a) : Term Γ a :=
  t.rename (fun {_} (v : Var [] _) => nomatch v)

@[simp] theorem Term.eval_closed {Γ : List Ty} (t : Term [] a) (ρ : Env Γ) :
    (t.closed : Term Γ a).eval ρ = t.eval Env.nil := by
  rw [closed, eval_rename]
  congr 1
  funext a v
  exact nomatch v

/-- Historical name: each value has a closed-program representative. Since
the bounded-search extension, this does not assert polynomial running time. -/
def Env.Feasible {Γ : List Ty} (ρ : Env Γ) : Prop := ∀ {a} (v : Var Γ a), InH (ρ v)

theorem Env.Feasible.cons {Γ : List Ty} {ρ : Env Γ} (h : ρ.Feasible) (x : H a) :
    Env.Feasible (Env.cons x.val ρ) := by
  intro b v
  cases v with
  | here => exact x.property
  | there v => exact h v

/-- Uniformity is in the program, including its free numeric parameters. -/
def Uniform (A : Formula) : Prop :=
  ∀ (Δ : List Ty) (σ : Nat → Term Δ .nat), ∃ t : Term Δ A.rty,
    ∀ ρ : Env Δ, ρ.Feasible → Realizes A (fun i => (σ i).eval ρ) (t.eval ρ)

theorem Uniform.of_closed (t : Term [] A.rty)
    (ht : ∀ ρ : NEnv, Realizes A ρ (t.eval Env.nil)) : Uniform A := by
  intro Δ σ
  exact ⟨t.closed, fun ρ _ => by rw [Term.eval_closed]; exact ht _⟩

theorem Uniform.realizable {A : Formula} (h : Uniform A) (ρ : NEnv) : Realizable A ρ := by
  obtain ⟨t, ht⟩ := h [] (fun i => .num (ρ i))
  exact ⟨H.ofTerm t, ht Env.nil (fun v => nomatch v)⟩

inductive LogicalAxiom : Formula → Prop where
  | k (A B) : LogicalAxiom (.imp A (.imp B A))
  | s (A B C) : LogicalAxiom (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)))
  | pair (A B) : LogicalAxiom (.imp A (.imp B (.conj A B)))
  | left (A B) : LogicalAxiom (.imp (.conj A B) A)
  | right (A B) : LogicalAxiom (.imp (.conj A B) B)
  | inl (A B) : LogicalAxiom (.imp A (.disj A B))
  | inr (A B) : LogicalAxiom (.imp B (.disj A B))
  | cases (A B C) : LogicalAxiom
      (.imp (.imp A C) (.imp (.imp B C) (.imp (.disj A B) C)))
  | absurd (A) : LogicalAxiom (.imp Formula.bot A)
  | allElim (A v t) : A.FreeFor t v →
      LogicalAxiom (.imp (.all v A) (A.subst v t))
  | exIntro (A v t) : A.FreeFor t v →
      LogicalAxiom (.imp (A.subst v t) (.ex v A))
  | allShift (A B v) : v ∉ A.freeVars →
      LogicalAxiom (.imp (.all v (.imp A B)) (.imp A (.all v B)))
  | exShift (A B v) : v ∉ B.freeVars →
      LogicalAxiom (.imp (.all v (.imp A B)) (.imp (.ex v A) B))
  | eqRefl (t) : LogicalAxiom (.eq t t)
  | eqSubst (A : Formula) (v : Nat) (s t : ATerm) : A.FreeFor s v → A.FreeFor t v →
      LogicalAxiom (.imp (.eq s t) (.imp (A.subst v s) (A.subst v t)))

theorem Realizes.set_fresh (A : Formula) (ρ : NEnv) (v n : Nat)
    (h : v ∉ A.freeVars) (r : A.rty.Val) :
    Realizes A (ρ.set v n) r ↔ Realizes A ρ r := by
  apply Realizes.env_congr
  intro i hi
  have hn : i ≠ v := by intro he; subst i; exact h hi
  simp [NEnv.set, hn]

theorem LogicalAxiom.uniform {A : Formula} (h : LogicalAxiom A) : Uniform A := by
  cases h with
  | k A B =>
      apply Uniform.of_closed (.lam (.lam (.var (.there .here))))
      intro ρ r hr _ _
      exact hr
  | s A B C =>
      apply Uniform.of_closed (.lam (.lam (.lam
        (.app (.app (.var (.there (.there .here))) (.var .here))
          (.app (.var (.there .here)) (.var .here))))))
      intro ρ f hf g hg r hr
      exact hf r hr (g.app r) (hg r hr)
  | pair A B =>
      apply Uniform.of_closed (.lam (.lam (.pair (.var (.there .here)) (.var .here))))
      intro ρ r hr s hs
      exact ⟨hr, hs⟩
  | left A B =>
      apply Uniform.of_closed (.lam (.fst (.var .here)))
      intro ρ r hr
      exact hr.1
  | right A B =>
      apply Uniform.of_closed (.lam (.snd (.var .here)))
      intro ρ r hr
      exact hr.2
  | inl A B =>
      apply Uniform.of_closed (.lam (.pair (.num 0) (.pair (.var .here) (Term.default B.rty))))
      intro ρ r hr
      exact Or.inl ⟨rfl, hr⟩
  | inr A B =>
      apply Uniform.of_closed (.lam (.pair (.num 1) (.pair (Term.default A.rty) (.var .here))))
      intro ρ r hr
      exact Or.inr ⟨by change (1 : Nat) ≠ 0; decide, hr⟩
  | cases A B C =>
      apply Uniform.of_closed (.lam (.lam (.lam (.cond (.fst (.var .here))
        (.app (.var (.there (.there .here))) (.fst (.snd (.var .here))))
        (.app (.var (.there .here)) (.snd (.snd (.var .here))))))))
      intro ρ f hf g hg r hr
      change Realizes C ρ (if r.val.1 = 0 then f.val r.val.2.1 else g.val r.val.2.2)
      rcases hr with ⟨hz, ha⟩ | ⟨hz, hb⟩
      · rw [if_pos hz]; exact hf r.snd.fst ha
      · rw [if_neg hz]; exact hg r.snd.snd hb
  | absurd A =>
      apply Uniform.of_closed (.lam (Term.default A.rty))
      intro ρ r hr
      exact False.elim (Nat.noConfusion hr)
  | allElim A v t fresh =>
      intro Δ σ
      let q : Term (Formula.rty (.all v A) :: Δ) A.rty :=
        .app (.var .here) (t.program (fun i => (σ i).weaken))
      refine ⟨.lam (q.cast (A.rty_subst v t).symm), ?_⟩
      intro ρ hρ r hr
      let ν : NEnv := fun i => (σ i).eval ρ
      have he : q.eval (Env.cons r.val ρ) = r.val (t.eval ν) := by
        simp [q, Term.eval, ATerm.eval_program, Env.cons, ν]
      have hh := (Realizes.subst A t v ν fresh (r.app (H.num (t.eval ν)))).mpr (hr (t.eval ν))
      simpa only [Term.eval, Term.eval_cast, he, H.val_cast, H.app, H.num, H.ofTerm] using hh
  | exIntro A v t fresh =>
      intro Δ σ
      let q : Term ((A.subst v t).rty :: Δ) A.rty :=
        (Term.var .here).cast (A.rty_subst v t)
      refine ⟨.lam (.pair (t.program (fun i => (σ i).weaken)) q), ?_⟩
      intro ρ hρ r hr
      let ν : NEnv := fun i => (σ i).eval ρ
      have he : (t.program (fun i => (σ i).weaken)).eval (Env.cons r.val ρ) = t.eval ν := by
        simp [ATerm.eval_program, ν]
      let rr : H A.rty := r.cast (A.rty_subst v t)
      have hh := (Realizes.subst A t v ν fresh rr).mp
        (by simpa only [rr, H.cast_symm] using hr)
      change Realizes A (NEnv.set (fun i => (σ i).eval ρ) v
        ((t.program (fun i => (σ i).weaken)).eval (Env.cons r.val ρ)))
        (q.eval (Env.cons r.val ρ))
      rw [he]
      simpa [q, rr, H.val_cast, Term.eval] using hh
  | allShift A B v fresh =>
      apply Uniform.of_closed (.lam (.lam (.lam
        (.app (.app (.var (.there (.there .here))) (.var .here)) (.var (.there .here))))))
      intro ρ f hf r hr n
      exact hf n r ((Realizes.set_fresh A ρ v n fresh r.val).mpr hr)
  | exShift A B v fresh =>
      apply Uniform.of_closed (.lam (.lam
        (.app (.app (.var (.there .here)) (.fst (.var .here))) (.snd (.var .here)))))
      intro ρ f hf r hr
      exact (Realizes.set_fresh B ρ v r.val.1 fresh _).mp (hf r.val.1 r.snd hr)
  | eqRefl t =>
      apply Uniform.of_closed .unit
      intro ρ; rfl
  | eqSubst A v s t hs ht =>
      intro Δ σ
      let q : Term ((A.subst v s).rty :: .unit :: Δ) (A.subst v t).rty :=
        ((Term.var .here).cast (A.rty_subst v s)).cast (A.rty_subst v t).symm
      refine ⟨.lam (.lam q), ?_⟩
      intro ρ hρ eqr he r hr
      let ν : NEnv := fun i => (σ i).eval ρ
      let rr : H A.rty := r.cast (A.rty_subst v s)
      have hh := (Realizes.subst A s v ν hs rr).mp (by simpa only [rr, H.cast_symm] using hr)
      change s.eval ν = t.eval ν at he
      rw [he] at hh
      have hh' := (Realizes.subst A t v ν ht rr).mpr hh
      simpa [q, rr, H.val_cast, Term.eval] using hh'

/-- The proof constructors contain no realizability or truth premise. -/
inductive Deduction (Ax : Formula → Prop) (Γ : List Formula) : Formula → Prop where
  | ax : Ax A → Deduction Ax Γ A
  | hyp : A ∈ Γ → Deduction Ax Γ A
  | logic : LogicalAxiom A → Deduction Ax Γ A
  | mp : Deduction Ax Γ (.imp A B) → Deduction Ax Γ A → Deduction Ax Γ B
  | gen (v) : (∀ B ∈ Γ, v ∉ B.freeVars) → Deduction Ax Γ A → Deduction Ax Γ (.all v A)

def UniformFrom (Γ : List Formula) (A : Formula) : Prop :=
  ∀ (Δ : List Ty) (σ : Nat → Term Δ .nat)
    (rs : ∀ B, B ∈ Γ → Term Δ B.rty), ∃ t : Term Δ A.rty,
      ∀ ρ : Env Δ, ρ.Feasible →
        (∀ B (hB : B ∈ Γ), Realizes B (fun i => (σ i).eval ρ) ((rs B hB).eval ρ)) →
        Realizes A (fun i => (σ i).eval ρ) (t.eval ρ)

/-- Global deduction induction. Uniform axiom realizers, rather than
pointwise realizability of open axiom instances, are the premise. -/
theorem Deduction.uniform {Ax : Formula → Prop} (axioms : ∀ A, Ax A → Uniform A)
    {Γ : List Formula} {A : Formula} (d : Deduction Ax Γ A) : UniformFrom Γ A := by
  induction d with
  | ax h =>
      intro Δ σ rs
      obtain ⟨t, ht⟩ := axioms _ h Δ σ
      exact ⟨t, fun ρ hρ _ => ht ρ hρ⟩
  | hyp h => exact fun Δ σ rs => ⟨rs _ h, fun _ _ hs => hs _ h⟩
  | logic h =>
      intro Δ σ rs
      obtain ⟨t, ht⟩ := h.uniform Δ σ
      exact ⟨t, fun ρ hρ _ => ht ρ hρ⟩
  | mp d₁ d₂ ih₁ ih₂ =>
      intro Δ σ rs
      obtain ⟨f, hf⟩ := ih₁ Δ σ rs
      obtain ⟨t, ht⟩ := ih₂ Δ σ rs
      refine ⟨.app f t, fun ρ hρ hs => ?_⟩
      exact hf ρ hρ hs ⟨t.eval ρ, inH_eval t ρ hρ⟩ (ht ρ hρ hs)
  | gen v fresh d ih =>
      intro Δ σ rs
      let σ' : Nat → Term (.nat :: Δ) .nat :=
        fun i => if i = v then .var .here else (σ i).weaken
      obtain ⟨t, ht⟩ := ih (.nat :: Δ) σ' (fun B hB => (rs B hB).weaken)
      refine ⟨.lam t, fun ρ hρ hs n => ?_⟩
      have henv : (fun i => (σ' i).eval (Env.cons n ρ)) =
          NEnv.set (fun i => (σ i).eval ρ) v n := by
        funext i
        by_cases h : i = v <;> simp [σ', NEnv.set, Term.eval, Env.cons, h]
      have hh := ht (Env.cons n ρ) (hρ.cons (H.num n)) (fun B hB => by
        rw [Term.eval_weaken, henv]
        exact (Realizes.set_fresh B _ v n (fresh B hB) _).mpr (hs B hB))
      simpa only [henv] using hh

/-- Arbitrary realized assumptions may be used at a fixed environment.
The uniform extraction above is what makes generalization sound. -/
theorem Deduction.sound {Ax : Formula → Prop} (axioms : ∀ A, Ax A → Uniform A)
    (ρ : NEnv) : DerivationSound (Deduction Ax) ρ := by
  classical
  intro Γ A hs d
  let rs : ∀ B, B ∈ Γ → H B.rty := fun B hB => Classical.choose (hs B hB)
  obtain ⟨t, ht⟩ := d.uniform axioms [] (fun i => .num (ρ i)) (fun B hB => (rs B hB).code)
  refine ⟨H.ofTerm t, ht Env.nil (fun v => nomatch v) ?_⟩
  intro B hB
  simpa only [H.eval_code, Term.eval] using Classical.choose_spec (hs B hB)

end PNP.Intuitionistic
