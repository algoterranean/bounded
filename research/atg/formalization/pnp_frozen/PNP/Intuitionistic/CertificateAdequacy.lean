import PNP.Intuitionistic.Realizability

/-! Pointwise adequacy for finite-certificate formulas. Unbounded existential
quantifiers are allowed, but positive universal quantifiers must be bounded.
The proof constructs finite tables in H. It asserts no uniform feasible
procedure for choosing certificates as their free numeric parameters vary.
-/
namespace PNP.Intuitionistic

theorem ATerm.eval_set_of_not_mem (t : ATerm) (ρ : NEnv) (v n : Nat)
    (h : v ∉ t.vars) : t.eval (ρ.set v n) = t.eval ρ := by
  induction t <;> simp_all [ATerm.vars, ATerm.eval, NEnv.set, eq_comm]

theorem realizable_conj_iff (A B : Formula) (ρ : NEnv) :
    Realizable (.conj A B) ρ ↔ Realizable A ρ ∧ Realizable B ρ := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨⟨r.fst, hr.1⟩, ⟨r.snd, hr.2⟩⟩
  · rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    exact ⟨r.pair s, hr, hs⟩

theorem realizable_disj_iff (A B : Formula) (ρ : NEnv) :
    Realizable (.disj A B) ρ ↔ Realizable A ρ ∨ Realizable B ρ := by
  constructor
  · rintro ⟨r, hr⟩
    rcases hr with ⟨_, ha⟩ | ⟨_, hb⟩
    · exact Or.inl ⟨r.snd.fst, ha⟩
    · exact Or.inr ⟨r.snd.snd, hb⟩
  · rintro (⟨r, hr⟩ | ⟨r, hr⟩)
    · exact ⟨_, disj_left (B := B) r hr⟩
    · exact ⟨_, disj_right (A := A) r hr⟩

/-- This equivalence is pointwise in the fixed formula and numeric environment. -/
theorem realizable_imp_iff (A B : Formula) (ρ : NEnv) :
    Realizable (.imp A B) ρ ↔ (Realizable A ρ → Realizable B ρ) := by
  classical
  constructor
  · rintro ⟨f, hf⟩ ⟨r, hr⟩
    exact ⟨f.app r, hf r hr⟩
  · intro h
    by_cases ha : Realizable A ρ
    · obtain ⟨s, hs⟩ := h ha
      exact ⟨H.const s, fun _ _ => hs⟩
    · exact ⟨H.default _, fun r hr => (ha ⟨r, hr⟩).elim⟩

theorem realizable_bAll_iff (v : Nat) (t : ATerm) (A : Formula) (ρ : NEnv)
    (fresh : v ∉ t.vars) :
    Realizable (Formula.bAll v t A) ρ ↔
      ∀ n, n ≤ t.eval ρ → Realizable A (ρ.set v n) := by
  classical
  constructor
  · rintro ⟨f, hf⟩ n hn
    refine ⟨(f.app (H.num n)).app H.unit, hf n H.unit ?_⟩
    change (ρ.set v n v) ≤ t.eval (ρ.set v n)
    simpa only [NEnv.set_same, t.eval_set_of_not_mem ρ v n fresh] using hn
  · intro h
    let entries : Nat → H (.arr .unit A.rty) := fun n =>
      if hn : n ≤ t.eval ρ then H.const (Classical.choose (h n hn)) else H.default _
    refine ⟨H.table (H.default _) entries (t.eval ρ + 1), ?_⟩
    intro n u hu
    have hn : n ≤ t.eval ρ := by
      change ρ.set v n v ≤ t.eval (ρ.set v n) at hu
      simpa only [NEnv.set_same, t.eval_set_of_not_mem ρ v n fresh] using hu
    change Realizes A (ρ.set v n)
      ((H.table (H.default _) entries (t.eval ρ + 1)).val n u.val)
    rw [H.table_lookup]
    simp only [if_pos (show n < t.eval ρ + 1 by omega), entries, dif_pos hn, H.const]
    exact Classical.choose_spec (h n hn)

inductive Certificate : Formula → Prop where
  | eq (s t) : Certificate (.eq s t)
  | le (s t) : Certificate (.le s t)
  | conj : Certificate A → Certificate B → Certificate (.conj A B)
  | disj : Certificate A → Certificate B → Certificate (.disj A B)
  | imp : Certificate A → Certificate B → Certificate (.imp A B)
  | ex (v) : Certificate A → Certificate (.ex v A)
  | ball (v t) : v ∉ t.vars → Certificate A → Certificate (Formula.bAll v t A)

/-- Truth and realizability agree for each fixed certificate instance.
This class includes Beta, Pow, RunWithin, Sat, Good, and Fail as encoded below;
it does not include the unbounded outer universals of S_bin. -/
theorem Certificate.adequate {A : Formula} (cert : Certificate A) (ρ : NEnv) :
    A.truth ρ ↔ Realizable A ρ := by
  induction cert generalizing ρ with
  | eq s t =>
      constructor
      · intro h; exact ⟨H.unit, h⟩
      · rintro ⟨_, h⟩; exact h
  | le s t =>
      constructor
      · intro h; exact ⟨H.unit, h⟩
      · rintro ⟨_, h⟩; exact h
  | conj _ _ iha ihb =>
      rw [realizable_conj_iff]
      exact and_congr (iha ρ) (ihb ρ)
  | disj _ _ iha ihb =>
      rw [realizable_disj_iff]
      exact or_congr (iha ρ) (ihb ρ)
  | imp _ _ iha ihb =>
      rw [realizable_imp_iff]
      exact imp_congr (iha ρ) (ihb ρ)
  | ex v _ ih =>
      rw [realizable_ex_iff]
      exact exists_congr (fun n => ih (ρ.set v n))
  | ball v t fresh _ ih =>
      rw [realizable_bAll_iff v t _ ρ fresh]
      change (∀ n, ρ.set v n v ≤ t.eval (ρ.set v n) → _) ↔ _
      simp only [NEnv.set_same, t.eval_set_of_not_mem ρ v _ fresh]
      exact forall_congr' (fun n => imp_congr_right (fun _ => ih (ρ.set v n)))

def Formula.isCertificate : Formula → Bool
  | .eq _ _ | .le _ _ => true
  | .conj A B | .disj A B | .imp A B => A.isCertificate && B.isCertificate
  | .ex _ A => A.isCertificate
  | .all v (.imp (.le (.var w) t) A) =>
      (v == w) && !(t.vars.contains v) && A.isCertificate
  | .all _ _ => false

theorem certificate_of_check : (A : Formula) → A.isCertificate = true → Certificate A
  | .eq s t, _ => .eq s t
  | .le s t, _ => .le s t
  | .conj A B, h => by
      have hab : A.isCertificate = true ∧ B.isCertificate = true := by simpa [Formula.isCertificate] using h
      exact .conj (certificate_of_check A hab.1) (certificate_of_check B hab.2)
  | .disj A B, h => by
      have hab : A.isCertificate = true ∧ B.isCertificate = true := by simpa [Formula.isCertificate] using h
      exact .disj (certificate_of_check A hab.1) (certificate_of_check B hab.2)
  | .imp A B, h => by
      have hab : A.isCertificate = true ∧ B.isCertificate = true := by simpa [Formula.isCertificate] using h
      exact .imp (certificate_of_check A hab.1) (certificate_of_check B hab.2)
  | .ex v A, h => .ex v (certificate_of_check A h)
  | .all v (.imp (.le (.var w) t) A), h => by
      have hh : v = w ∧ v ∉ t.vars ∧ A.isCertificate = true := by
        simpa [Formula.isCertificate, Bool.and_eq_true, and_assoc] using h
      obtain ⟨rfl, fresh, hc⟩ := hh
      exact .ball v t fresh (certificate_of_check A hc)
  | .all _ (.eq _ _), h | .all _ (.le _ _), h | .all _ (.conj _ _), h
  | .all _ (.disj _ _), h | .all _ (.all _ _), h | .all _ (.ex _ _), h => by
      simp [Formula.isCertificate] at h
  | .all _ (.imp (.eq _ _) _), h | .all _ (.imp (.conj _ _) _), h
  | .all _ (.imp (.disj _ _) _), h | .all _ (.imp (.imp _ _) _), h
  | .all _ (.imp (.all _ _) _), h | .all _ (.imp (.ex _ _) _), h => by
      simp [Formula.isCertificate] at h
  | .all _ (.imp (.le (.num _) _) _), h | .all _ (.imp (.le (.add _ _) _) _), h
  | .all _ (.imp (.le (.mul _ _) _) _), h | .all _ (.imp (.le (.half _) _) _), h
  | .all _ (.imp (.le (.len _) _) _), h | .all _ (.imp (.le (.smash _ _) _) _), h => by
      simp [Formula.isCertificate] at h

end PNP.Intuitionistic
