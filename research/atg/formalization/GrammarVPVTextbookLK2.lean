import GrammarVPVTextbookSyntax

/-! Exact rule forms of Cook--Nguyen PK (Fig. 1.1), LK (Sec. 2.3),
and LK2 (Sec. 4.4, Def. 4.25--4.26): primitive negation/conjunction/
disjunction, separate structural rules, both sorted quantifiers, and
the explicit equality congruence sequents. Right contexts follow
the printed append convention. -/
namespace ATG.GrammarVPVTextbookLK2
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVTextbookSyntax
open ATG.GrammarVPVCodedSubstitution ATG.GrammarVPVProofSemantics ATG.GrammarVPVLanguage
open ATG.GrammarVPVUniversalSourceLK ATG.GrammarVPVAllFormedNamed
noncomputable section

abbrev Ctx {k : Nat} (ctx : Fin k→Ty) := List (CNFormula ctx)

def eqArgs {k n : Nat} {ctx : Fin k→Ty} {arg : Fin n→Ty}
    (a b : (j : Fin n)→CTerm k ctx (arg j)) : Ctx ctx :=
  List.ofFn fun j=>.equal (a j) (b j)

/-- Actual typed encoding of CN's written inference schemata.
Each eigenvariable is the new leading free variable of the
premise, and cnWeak witnesses its absence from the conclusion. -/
inductive Derive (T : Set LiteralAxiom) :
    {k : Nat}→{ctx : Fin k→Ty}→Ctx ctx→Ctx ctx→Prop where
  | id {k : Nat} {ctx : Fin k→Ty} (a : CNFormula ctx) : Derive T [a] [a]
  | top {k : Nat} {ctx : Fin k→Ty} : Derive T (ctx:=ctx) [] [.top]
  | bot {k : Nat} {ctx : Fin k→Ty} : Derive T (ctx:=ctx) [.bot] []
  | theoryAxiom {k : Nat} {ctx : Fin k→Ty} (a : LiteralAxiom) (ha : a∈T)
      (sub : CSubs a.ctx ctx) : Derive T [] [fromMatrix (cmsubst sub a.matrix)]
  | weakL {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} (a : CNFormula ctx)
      (d : Derive T Γ Δ) : Derive T (a::Γ) Δ
  | weakR {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} (a : CNFormula ctx)
      (d : Derive T Γ Δ) : Derive T Γ (Δ++[a])
  | exchL {k : Nat} {ctx : Fin k→Ty} {Γ₁ Γ₂ Δ : Ctx ctx} {a b : CNFormula ctx}
      (d : Derive T (Γ₁++a::b::Γ₂) Δ) : Derive T (Γ₁++b::a::Γ₂) Δ
  | exchR {k : Nat} {ctx : Fin k→Ty} {Γ Δ₁ Δ₂ : Ctx ctx} {a b : CNFormula ctx}
      (d : Derive T Γ (Δ₁++a::b::Δ₂)) : Derive T Γ (Δ₁++b::a::Δ₂)
  | contrL {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} {a : CNFormula ctx}
      (d : Derive T (Γ++[a,a]) Δ) : Derive T (Γ++[a]) Δ
  | contrR {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} {a : CNFormula ctx}
      (d : Derive T Γ (Δ++[a,a])) : Derive T Γ (Δ++[a])
  | negL {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} {a : CNFormula ctx}
      (d : Derive T Γ (Δ++[a])) : Derive T (.neg a::Γ) Δ
  | negR {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} {a : CNFormula ctx}
      (d : Derive T (a::Γ) Δ) : Derive T Γ (Δ++[.neg a])
  | andL {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} {a b : CNFormula ctx}
      (d : Derive T (a::b::Γ) Δ) : Derive T (.and a b::Γ) Δ
  | andR {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} {a b : CNFormula ctx}
      (l : Derive T Γ (Δ++[a])) (r : Derive T Γ (Δ++[b])) :
      Derive T Γ (Δ++[.and a b])
  | orL {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} {a b : CNFormula ctx}
      (l : Derive T (a::Γ) Δ) (r : Derive T (b::Γ) Δ) :
      Derive T (.or a b::Γ) Δ
  | orR {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} {a b : CNFormula ctx}
      (d : Derive T Γ (Δ++[a,b])) : Derive T Γ (Δ++[.or a b])
  | cut {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} {a : CNFormula ctx}
      (l : Derive T Γ (Δ++[a])) (r : Derive T (a::Γ) Δ) : Derive T Γ Δ
  | allL {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} {s : Ty}
      {p : CNFormula (PushCtx s ctx)} (t : CTerm k ctx s)
      (d : Derive T (cnInst p t::Γ) Δ) : Derive T (.all s p::Γ) Δ
  | allR {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} {s : Ty}
      {p : CNFormula (PushCtx s ctx)}
      (d : Derive T (Γ.map (cnWeak s)) (Δ.map (cnWeak s)++[p])) :
      Derive T Γ (Δ++[.all s p])
  | exL {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} {s : Ty}
      {p : CNFormula (PushCtx s ctx)}
      (d : Derive T (p::Γ.map (cnWeak s)) (Δ.map (cnWeak s))) :
      Derive T (.ex s p::Γ) Δ
  | exR {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} {s : Ty}
      {p : CNFormula (PushCtx s ctx)} (t : CTerm k ctx s)
      (d : Derive T Γ (Δ++[cnInst p t])) : Derive T Γ (Δ++[.ex s p])
  -- E1', E1'', E2', E2'', E3', E3'' are uniform in the sort.
  | E1 {k : Nat} {ctx : Fin k→Ty} {s : Ty} (t : CTerm k ctx s) :
      Derive T [] [.equal t t]
  | E2 {k : Nat} {ctx : Fin k→Ty} {s : Ty} (t u : CTerm k ctx s) :
      Derive T [.equal t u] [.equal u t]
  | E3 {k : Nat} {ctx : Fin k→Ty} {s : Ty} (t u v : CTerm k ctx s) :
      Derive T [.equal t u,.equal u v] [.equal t v]
  -- E4', E4'': both result sorts, all actual formed function symbols.
  | E4 {k n : Nat} {ctx : Fin k→Ty} {arg : Fin n→Ty} {s : Ty}
      (f : Code n arg s) (a b : (j : Fin n)→CTerm k ctx (arg j)) :
      Derive T (eqArgs a b) [.equal (.app f a) (.app f b)]
  -- E5': the two non-equality predicates of CN's L_FP vocabulary.
  | E5le {k : Nat} {ctx : Fin k→Ty} (a a' b b' : CTerm k ctx Ty.num) :
      Derive T [.equal a a',.equal b b',.le a b] [.le a' b']
  | E5bit {k : Nat} {ctx : Fin k→Ty} (a a' : CTerm k ctx Ty.num)
      (b b' : CTerm k ctx Ty.str) :
      Derive T [.equal a a',.equal b b',.bit a b] [.bit a' b']

def Valid (M : Interp) {k : Nat} {ctx : Fin k→Ty} (Γ Δ : Ctx ctx) : Prop :=
  ∀ x : IEnv M ctx,(∀ p∈Γ,cnSat M x p)→(∀ p∈Δ,¬cnSat M x p)→False

theorem valid_iff (M : Interp) {k : Nat} {ctx : Fin k→Ty} (Γ Δ : Ctx ctx) :
    Valid M Γ Δ ↔ ∀ x : IEnv M ctx,(∀ p∈Γ,cnSat M x p)→∃ p∈Δ,cnSat M x p := by
  classical
  constructor
  · intro h x hl
    by_contra he
    exact h x hl (fun p hp ht=>he ⟨p,hp,ht⟩)
  · rintro h x hl hr
    obtain ⟨p,hp,ht⟩:=h x hl
    exact hr p hp ht

theorem eqArgs_sound (M : Interp) {k n : Nat} {ctx : Fin k→Ty} {arg : Fin n→Ty}
    (x : IEnv M ctx) (a b : (j : Fin n)→CTerm k ctx (arg j))
    (h : ∀ p∈eqArgs a b,cnSat M x p) :
    (fun j=>ev M x (realizeTerm (a j)))=(fun j=>ev M x (realizeTerm (b j))) := by
  funext j
  apply (cn_equal M x _ _).mp
  apply h (.equal (a j) (b j))
  unfold eqArgs
  exact List.mem_ofFn.mpr ⟨j,rfl⟩

theorem sound (M : Interp) {T : Set LiteralAxiom} (hm : Models M (Image T))
    {k : Nat} {ctx : Fin k→Ty} {Γ Δ : Ctx ctx} (d : Derive T Γ Δ) : Valid M Γ Δ := by
  classical
  induction d with
  | id a=>intro x hl hr; exact hr a (by simp) (hl a (by simp))
  | top=>intro x hl hr; exact hr .top (by simp) (cn_top M x)
  | bot=>intro x hl hr; exact cn_bot M x (hl .bot (by simp))
  | theoryAxiom a ha sub=>
    intro x hl hr
    apply hr _ (List.mem_cons_self ..)
    rw [fromMatrix_correct,realize_cmsubst]
    exact (sat_msubst M _ _ _).mpr (hm (realizeAxiom a) ⟨a,ha,rfl⟩ _)
  | weakL a d ih=>
    intro x hl hr
    exact ih x (fun p hp=>hl p (List.mem_cons_of_mem _ hp)) hr
  | weakR a d ih=>
    intro x hl hr
    exact ih x hl (fun p hp=>hr p (List.mem_append_left _ hp))
  | exchL d ih=>
    intro x hl hr
    apply ih x _ hr
    intro p hp
    apply hl p
    simp only [List.mem_append,List.mem_cons] at hp ⊢
    tauto
  | exchR d ih=>
    intro x hl hr
    apply ih x hl
    intro p hp
    apply hr p
    simp only [List.mem_append,List.mem_cons] at hp ⊢
    tauto
  | contrL d ih=>
    intro x hl hr
    apply ih x _ hr
    intro p hp
    apply hl p
    simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hp ⊢
    tauto
  | contrR d ih=>
    intro x hl hr
    apply ih x hl
    intro p hp
    apply hr p
    simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hp ⊢
    tauto
  | negL d ih=>
    intro x hl hr
    apply ih x (fun p hp=>hl p (List.mem_cons_of_mem _ hp))
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact hr p hp
    · obtain rfl:=List.mem_singleton.mp hp
      exact (cn_neg M x _).mp (hl _ (List.mem_cons_self ..))
  | negR d ih=>
    intro x hl hr
    have hn := hr _ (List.mem_append_right _ (List.mem_singleton_self _))
    have ha := Classical.not_not.mp (fun hf=>hn ((cn_neg M x _).mpr hf))
    apply ih x _ (fun p hp=>hr p (List.mem_append_left _ hp))
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ha
    · exact hl p hp
  | andL d ih=>
    intro x hl hr
    have h := (cn_and M x _ _).mp (hl _ (List.mem_cons_self ..))
    apply ih x _ hr
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact h.1
    · rcases List.mem_cons.mp hp with rfl|hp
      · exact h.2
      · exact hl _ (List.mem_cons_of_mem _ hp)
  | andR l r il ir=>
    intro x hl hr
    have h := hr _ (List.mem_append_right _ (List.mem_singleton_self _))
    apply h
    apply (cn_and M x _ _).mpr
    constructor
    · by_contra hf
      apply il x hl
      intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact hr _ (List.mem_append_left _ hp)
      · obtain rfl:=List.mem_singleton.mp hp
        exact hf
    · by_contra hf
      apply ir x hl
      intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact hr _ (List.mem_append_left _ hp)
      · obtain rfl:=List.mem_singleton.mp hp
        exact hf
  | orL l r il ir=>
    intro x hl hr
    have h := (cn_or M x _ _).mp (hl _ (List.mem_cons_self ..))
    rcases h with h|h
    · apply il x _ hr
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact h
      · exact hl _ (List.mem_cons_of_mem _ hp)
    · apply ir x _ hr
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact h
      · exact hl _ (List.mem_cons_of_mem _ hp)
  | orR d ih=>
    intro x hl hr
    have h := hr _ (List.mem_append_right _ (List.mem_singleton_self _))
    apply ih x hl
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact hr _ (List.mem_append_left _ hp)
    · rcases List.mem_cons.mp hp with rfl|hp
      · exact fun ht=>h ((cn_or M x _ _).mpr (Or.inl ht))
      · obtain rfl:=List.mem_singleton.mp hp
        exact fun ht=>h ((cn_or M x _ _).mpr (Or.inr ht))
  | cut l r il ir=>
    intro x hl hr
    apply il x hl
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact hr p hp
    · obtain rfl:=List.mem_singleton.mp hp
      intro ht
      apply ir x _ hr
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ht
      · exact hl _ hp
  | allL t d ih=>
    intro x hl hr
    apply ih x _ hr
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact (cn_inst M x t _).mpr ((cn_all M x _ _).mp (hl _ (List.mem_cons_self ..)) _)
    · exact hl _ (List.mem_cons_of_mem _ hp)
  | allR d ih=>
    intro x hl hr
    apply hr _ (List.mem_append_right _ (List.mem_singleton_self _))
    apply (cn_all M x _ _).mpr
    intro v
    by_contra hf
    apply ih (push M _ v x) _ _
    · intro p hp
      obtain ⟨a,ha,he⟩:=List.mem_map.mp hp
      rw [← he]
      exact (cn_weak M x _ v a).mpr (hl a ha)
    · intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · obtain ⟨a,ha,he⟩:=List.mem_map.mp hp
        rw [← he]
        exact fun ht=>hr a (List.mem_append_left _ ha) ((cn_weak M x _ v a).mp ht)
      · obtain rfl:=List.mem_singleton.mp hp
        exact hf
  | exL d ih=>
    intro x hl hr
    obtain ⟨v,hv⟩ := (cn_ex M x _ _).mp (hl _ (List.mem_cons_self ..))
    apply ih (push M _ v x) _ _
    · intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact hv
      · obtain ⟨a,ha,he⟩:=List.mem_map.mp hp
        rw [← he]
        exact (cn_weak M x _ v a).mpr (hl _ (List.mem_cons_of_mem _ ha))
    · intro p hp
      obtain ⟨a,ha,he⟩:=List.mem_map.mp hp
      rw [← he]
      exact fun ht=>hr a ha ((cn_weak M x _ v a).mp ht)
  | exR t d ih=>
    intro x hl hr
    apply ih x hl
    intro p hp
    rcases List.mem_append.mp hp with hp|hp
    · exact hr _ (List.mem_append_left _ hp)
    · obtain rfl:=List.mem_singleton.mp hp
      intro ht
      exact hr _ (List.mem_append_right _ (List.mem_singleton_self _))
        ((cn_ex M x _ _).mpr ⟨_,(cn_inst M x t _).mp ht⟩)
  | E1 t=>
    intro x hl hr
    exact hr _ (List.mem_cons_self ..) ((cn_equal M x t t).mpr rfl)
  | E2 t u=>
    intro x hl hr
    exact hr _ (List.mem_cons_self ..) ((cn_equal M x u t).mpr
      ((cn_equal M x t u).mp (hl _ (List.mem_cons_self ..))).symm)
  | E3 t u v=>
    intro x hl hr
    apply hr _ (List.mem_cons_self ..)
    apply (cn_equal M x t v).mpr
    exact ((cn_equal M x t u).mp (hl _ (by simp))).trans ((cn_equal M x u v).mp (hl _ (by simp)))
  | E4 f a b=>
    intro x hl hr
    apply hr _ (List.mem_cons_self ..)
    apply (cn_equal M x _ _).mpr
    change M.applyOp (realizeCode f) (fun j=>ev M x (realizeTerm (a j)))=
      M.applyOp (realizeCode f) (fun j=>ev M x (realizeTerm (b j)))
    rw [eqArgs_sound M x a b hl]
  | E5le a a' b b'=>
    intro x hl hr
    apply hr _ (List.mem_cons_self ..)
    exact (cn_le_congr M x a a' b b' ((cn_equal M x a a').mp (hl _ (by simp)))
      ((cn_equal M x b b').mp (hl _ (by simp)))).mp (hl _ (by simp))
  | E5bit a a' b b'=>
    intro x hl hr
    apply hr _ (List.mem_cons_self ..)
    exact (cn_bit_congr M x a a' b b' ((cn_equal M x a a').mp (hl _ (by simp)))
      ((cn_equal M x b b').mp (hl _ (by simp)))).mp (hl _ (by simp))

def Provable (T : Set LiteralAxiom) (p : CNFormula EmptyCtx) : Prop := Derive T [] [p]

theorem theorem_sound (M : Interp) {T : Set LiteralAxiom} (hm : Models M (Image T))
    {p : CNFormula EmptyCtx} (d : Provable T p) : cnSat M (fun j=>Fin.elim0 j) p := by
  have h := (valid_iff M [] [p]).mp (sound M hm d)
  obtain ⟨q,hq,hs⟩:=h (fun j=>Fin.elim0 j) (by simp)
  rwa [List.mem_singleton.mp hq] at hs

theorem textbook_independent (T : Set LiteralAxiom) (h : SourceTrue T) :
    ¬Provable T textbookNterm ∧ ¬Provable T (.neg textbookNterm) := by
  constructor
  · intro d
    have hp := (textbookNterm_semantics Cut).mp (theorem_sound Cut (image_cut T h) d)
    exact formedSource_cut_false ((sat_cut _ _).mp hp)
  · intro d
    have hp := (cn_neg Std _ _).mp (theorem_sound Std (image_std T h) d)
    apply hp
    exact (textbookNterm_semantics Std).mpr ((sat_std _ _).mpr formedSource_std)

#print axioms valid_iff
#print axioms eqArgs_sound
#print axioms sound
#print axioms theorem_sound
#print axioms textbook_independent
end
end ATG.GrammarVPVTextbookLK2
