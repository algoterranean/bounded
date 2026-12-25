import GrammarVPVProofSemantics

/-! Actual typed classical multi-succedent sequent calculus. Universal
theory axioms have explicit term substitutions, and unrestricted
quantification uses a fresh typed de Bruijn variable. Soundness is
proved from the rules, not postulated. -/
namespace ATG.GrammarVPVLK
open ATG.GrammarVPVSorted ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas
open ATG.GrammarVPVTheory ATG.GrammarVPVProofSemantics
noncomputable section

abbrev Context {k : Nat} (ctx : Fin k→Ty) := List (Formula ctx)
def bot {k : Nat} {ctx : Fin k→Ty} : Formula ctx := .mat .falsum

/-- Classical LK in implicational/falsum/universal syntax. The structural
rule covers arbitrary exchange, weakening and contraction. The compact
Matrix constructor is unfolded by its two implication conversion axioms.
Equality replacement is actual capture-avoiding substitution. -/
inductive Derive (T : Set Universal) :
    {k : Nat}→{ctx : Fin k→Ty}→Context ctx→Context ctx→Prop where
  | id {k : Nat} {ctx : Fin k→Ty} (a : Formula ctx) :
      Derive T [a] [a]
  | theoryAxiom {k : Nat} {ctx : Fin k→Ty} (a : Universal) (ha : a∈T)
      (sub : Subs a.ctx ctx) :
      Derive T [] [.mat (msubst sub a.matrix)]
  | botL {k : Nat} {ctx : Fin k→Ty} : Derive T (ctx:=ctx) [bot] []
  | struct {k : Nat} {ctx : Fin k→Ty} {Γ Δ Γ' Δ' : Context ctx}
      (h : Derive T Γ Δ) (hl : ∀ q∈Γ,q∈Γ') (hr : ∀ q∈Δ,q∈Δ') :
      Derive T Γ' Δ'
  | cut {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Context ctx} {p : Formula ctx}
      (l : Derive T Γ (p::Δ)) (r : Derive T (p::Γ) Δ) :
      Derive T Γ Δ
  | impL {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Context ctx} {a b : Formula ctx}
      (l : Derive T Γ (a::Δ)) (r : Derive T (b::Γ) Δ) :
      Derive T (.impl a b::Γ) Δ
  | impR {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Context ctx} {a b : Formula ctx}
      (h : Derive T (a::Γ) (b::Δ)) :
      Derive T Γ (.impl a b::Δ)
  | allL {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Context ctx} {s : Ty}
      {p : Formula (PushCtx s ctx)} (t : Term ctx s)
      (h : Derive T (instantiate p t::Γ) Δ) :
      Derive T (.all s p::Γ) Δ
  | allR {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Context ctx} {s : Ty}
      {p : Formula (PushCtx s ctx)}
      (h : Derive T (Γ.map (weaken s)) (p::Δ.map (weaken s))) :
      Derive T Γ (.all s p::Δ)
  | eqRefl {k : Nat} {ctx : Fin k→Ty} {s : Ty} (t : Term ctx s) :
      Derive T [] [.mat (.equal t t)]
  | eqReplace {k : Nat} {ctx : Fin k→Ty} {s : Ty} (a b : Term ctx s)
      (p : Formula (PushCtx s ctx)) :
      Derive T [.mat (.equal a b),instantiate p a] [instantiate p b]
  | matrixImpForward {k : Nat} {ctx : Fin k→Ty} (a b : Matrix ctx) :
      Derive T [.mat (.impl a b)] [.impl (.mat a) (.mat b)]
  | matrixImpBackward {k : Nat} {ctx : Fin k→Ty} (a b : Matrix ctx) :
      Derive T [.impl (.mat a) (.mat b)] [.mat (.impl a b)]

/-- Equivalent classical definition of sequent validity using a
counterassignment: all antecedents true, all succedents false. -/
def Valid (M : Interp) {k : Nat} {ctx : Fin k→Ty} (Γ Δ : Context ctx) : Prop :=
  ∀ x : IEnv M ctx,(∀ p∈Γ,sat M x p)→(∀ p∈Δ,¬sat M x p)→False

theorem valid_iff (M : Interp) {k : Nat} {ctx : Fin k→Ty} (Γ Δ : Context ctx) :
    Valid M Γ Δ ↔ ∀ x : IEnv M ctx,(∀ p∈Γ,sat M x p)→∃ p∈Δ,sat M x p := by
  classical
  constructor
  · intro h x hl
    by_contra he
    exact h x hl (fun p hp ht=>he ⟨p,hp,ht⟩)
  · rintro h x hl hr
    obtain ⟨p,hp,ht⟩:=h x hl
    exact hr p hp ht

theorem sound (M : Interp) {T : Set Universal} (hm : Models M T)
    {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Context ctx} (d : Derive T Γ Δ) :
    Valid M Γ Δ := by
  classical
  induction d with
  | id a =>
    intro x hl hr
    exact hr a (by simp) (hl a (by simp))
  | theoryAxiom a ha sub =>
    intro x hl hr
    apply hr _ (List.mem_cons_self ..)
    exact (sat_msubst M sub x a.matrix).mpr (hm a ha _)
  | botL =>
    intro x hl hr
    exact hl bot (by simp)
  | struct h hL hR ih =>
    intro x hl hr
    exact ih x (fun p hp=>hl p (hL p hp)) (fun q hq=>hr q (hR q hq))
  | cut d1 d2 ih1 ih2 =>
    intro x hl hr
    apply ih1 x hl
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · intro h
      apply ih2 x _ hr
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact h
      · exact hl _ ha
    · exact hr _ hq
  | impL d1 d2 ih1 ih2 =>
    intro x hl hr
    have hab := hl _ (List.mem_cons_self ..)
    apply ih1 x (fun q hq=>hl q (List.mem_cons_of_mem _ hq))
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · intro ha
      apply ih2 x _ hr
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact hab ha
      · exact hl _ (List.mem_cons_of_mem _ hp)
    · exact hr _ hq
  | impR d ih =>
    intro x hl hr
    apply hr _ (List.mem_cons_self ..)
    intro ha
    by_contra hb
    apply ih x _ _
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ha
      · exact hl _ hp
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact hb
      · exact hr _ (List.mem_cons_of_mem _ hp)
  | allL t d ih =>
    intro x hl hr
    apply ih x _ hr
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · apply (sat_instantiate M x t _).mpr
      exact (hl _ (List.mem_cons_self ..)) (ev M x t)
    · exact hl _ (List.mem_cons_of_mem _ hq)
  | allR d ih =>
    intro x hl hr
    apply hr _ (List.mem_cons_self ..)
    intro v
    by_contra hp
    apply ih (push M _ v x) _ _
    · intro q hq
      obtain ⟨a,ha,he⟩:=List.mem_map.mp hq
      rw [← he]
      exact (sat_weaken M _ x v a).mpr (hl a ha)
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact hp
      · obtain ⟨a,ha,he⟩:=List.mem_map.mp hq
        rw [← he]
        exact fun ht=>hr a (List.mem_cons_of_mem _ ha) ((sat_weaken M _ x v a).mp ht)
  | eqRefl t =>
    intro x hl hr
    apply hr _ (List.mem_cons_self ..)
    rfl
  | eqReplace a b p =>
    intro x hl hr
    have he : ev M x a=ev M x b := hl _ (List.mem_cons_self ..)
    have ha := (sat_instantiate M x a p).mp (hl (instantiate p a) (by simp))
    apply hr _ (List.mem_cons_self ..)
    exact (sat_instantiate M x b p).mpr (he ▸ ha)
  | matrixImpForward a b =>
    intro x hl hr
    exact hr (.impl (.mat a) (.mat b)) (by simp) (hl (.mat (.impl a b)) (by simp))
  | matrixImpBackward a b =>
    intro x hl hr
    exact hr (.mat (.impl a b)) (by simp) (hl (.impl (.mat a) (.mat b)) (by simp))

def Provable (T : Set Universal) (p : Formula EmptyCtx) : Prop :=
  Derive T [] [p]

theorem theorem_sound (M : Interp) {T : Set Universal} (hm : Models M T)
    {p : Formula EmptyCtx} (d : Provable T p) : sat M (fun j=>Fin.elim0 j) p := by
  classical
  have h := (valid_iff M [] [p]).mp (sound M hm d)
  obtain ⟨q,hq,hs⟩:=h (fun j=>Fin.elim0 j) (by simp)
  have he := List.mem_singleton.mp hq
  rwa [he] at hs

/-- Closed named N_term and its negation are unprovable in the actual
sorted classical calculus with all checked VPVExpanded axiom schemes.
No soundness predicate is assumed. -/
theorem N_term_nonproof : ¬Provable VPVExpanded N_term := by
  intro d
  have h := theorem_sound Cut cut_models d
  exact expanded_independent.2.2.2 ((sat_cut _ _).mp h)

theorem N_term_neg_nonproof : ¬Provable VPVExpanded (Formula.neg N_term) := by
  intro d
  have h := theorem_sound Std std_models d
  exact ((sat_std _ _).mp h) expanded_independent.2.2.1

theorem N_term_independent : ¬Provable VPVExpanded N_term ∧
    ¬Provable VPVExpanded (Formula.neg N_term) :=
  ⟨N_term_nonproof,N_term_neg_nonproof⟩

#print axioms valid_iff
#print axioms sound
#print axioms theorem_sound
#print axioms N_term_nonproof
#print axioms N_term_neg_nonproof
#print axioms N_term_independent
end
end ATG.GrammarVPVLK
