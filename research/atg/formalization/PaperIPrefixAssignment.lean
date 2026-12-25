import PaperIPrefixInternal

/-! Represented gate assignment in arbitrary V0 models: actual selected
subformula truth as an old bounded-number formula, not an externally
chosen truth assignment. -/
set_option linter.unusedSimpArgs false
namespace PaperI.PrefixAssignment
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical

/-- Evaluate the actual subtree at its root, and otherwise look in the
disjoint child intervals using the same arithmetic addresses as acquire. -/
def valueAt : Nat→Env→Formula→Formula
  | 0,e,p=>.and (.eq e.node e.base) (subBound e.ν id p)
  | d+1,e,p=>
    let root:=.and (.eq e.node e.base) (subBound e.ν id p)
    match p with
    | .not p=>.or root (valueAt d (e.child d .zero) p)
    | .and p q|.or p q=>.or root (.or (valueAt d (e.child d .zero) p) (valueAt d (e.child d .one) q))
    | .implies p q=>.or root (.or (valueAt d (e.child d .zero) (.not p)) (valueAt d (e.child d .one) q))
    | .allLE t p|.someLE t p=>.or root (.someLE (knownT e.ν e.W t) (valueAt d (e.boundChild d) p))
    | _=>root

def ValAt {M : Model} (u : M.Num→Prop) : Nat→MP M→Tree M→Prop
  | 0,g,e=>g.node=g.base∧e.eval u
  | d+1,g,.not e=>(g.node=g.base∧(.not e : Tree M).eval u)∨ValAt u d (g.child d M.zero) e
  | d+1,g,.all c es=>(g.node=g.base∧(.all c es : Tree M).eval u)∨
    ∃ i,strict M i c ∧ ValAt u d (g.child d i) (es i)
  | d+1,g,.any c es=>(g.node=g.base∧(.any c es : Tree M).eval u)∨
    ∃ i,strict M i c ∧ ValAt u d (g.child d i) (es i)
  | _,g,e=>g.node=g.base∧e.eval u

theorem replaceTrace_self (M : Model) (s : SEnv M) : replaceTrace M s (s 1)=s := by
  funext i
  by_cases h : i=1 <;> simp [replaceTrace,h]

theorem valAt_const {M : Model} (u : M.Num→Prop) (d : Nat) (g : MP M) (p : Prop) :
    ValAt u d g (.constant p)=(g.node=g.base∧p) := by cases d <;> rfl
theorem valAt_atom {M : Model} (u : M.Num→Prop) (d : Nat) (g : MP M) (i : M.Num) :
    ValAt u d g (.atom i)=(g.node=g.base∧u i) := by cases d <;> rfl

theorem valAt_updateν {M : Model} (u : M.Num→Prop) (d : Nat) (g : MP M) (ν : NEnv M) (e : Tree M) :
    ValAt u d {g with ν:=ν} e↔ValAt u d g e := by
  induction d generalizing g e with
  | zero=>rfl
  | succ d ih=>
    cases e with
    | atom i|constant p=>rfl
    | not p=>exact or_congr Iff.rfl (ih (g.child d M.zero) p)
    | all c es|any c es=>
      simp only [ValAt,MP.child]
      exact or_congr Iff.rfl (exists_congr (fun i=>and_congr Iff.rfl (ih (g.child d i) (es i))))

theorem valAt_boundChild {M : Model} (u : M.Num→Prop) (d : Nat) (g : MP M) (i : M.Num) (e : Tree M) :
    ValAt u d (g.boundChild d i) e↔ValAt u d (g.child d i) e :=
  valAt_updateν u d (g.child d i) (push i g.ν) e

theorem value_root_sem (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (e : Env) (n : NEnv M) (s : SEnv M) (p : Formula) (hp : NoSE p=true)
    (hW : (evalEnv M e n s).W=M.length (s 1)) :
    Eval M n s (.and (.eq e.node e.base) (subBound e.ν id p)) ↔
      (evalEnv M e n s).node=(evalEnv M e n s).base ∧
      (expandM M (evalEnv M e n s).ν (evalEnv M e n s).W s p).eval (fun i=>M.bit i (s 1)) := by
  simp only [Eval,eval_subBound,subNEnv,subSEnv,Function.comp_id]
  rw [hW,expandM_trace (basic_facts M H s) H s _ _ p hp,replaceTrace_self]
  rfl

set_option maxHeartbeats 4000000 in
theorem valueAt_exact (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (d : Nat) (e : Env) (n : NEnv M) (s : SEnv M) (p : Formula) (hp : NoSE p=true)
    (hW : (evalEnv M e n s).W=M.length (s 1)) :
    Eval M n s (valueAt d e p) ↔ ValAt (fun i=>M.bit i (s 1)) d (evalEnv M e n s)
      (expandM M (evalEnv M e n s).ν (evalEnv M e n s).W s p) := by
  induction d generalizing e n p with
  | zero=>exact value_root_sem M H e n s p hp hW
  | succ d ih=>
    cases p with
    | falsum|truth|eq _ _|le _ _=>
      have hh:=value_root_sem M H e n s _ hp hW
      simpa [valueAt,expandM,Tree.eval,valAt_const] using hh
    | strEq i j=>simp [NoSE] at hp
    | bit t i=>
      have hh:=value_root_sem M H e n s _ hp hW
      simp only [valueAt]
      unfold expandM at hh ⊢
      dsimp only at hh ⊢
      by_cases hi : i=1
      · simp only [hi,if_true] at hh ⊢
        split <;> simp_all only [if_true,if_false,valAt_atom,valAt_const,Tree.eval]
      · simp only [if_neg hi,valAt_const,Tree.eval] at hh ⊢
        exact hh
    | not p=>
      simp only [NoSE] at hp
      have hW' : (evalEnv M (e.child d .zero) n s).W=M.length (s 1) := hW
      rw [valueAt]
      change (Eval M n s (.and (.eq e.node e.base) (subBound e.ν id (.not p))) ∨ _) ↔ _
      rw [value_root_sem M H e n s (.not p) hp hW,ih _ _ _ hp hW',env_child_val]
      rfl
    | and p q|or p q=>
      simp only [NoSE,Bool.and_eq_true] at hp
      have hW0 : (evalEnv M (e.child d .zero) n s).W=M.length (s 1) := hW
      have hW1 : (evalEnv M (e.child d .one) n s).W=M.length (s 1) := hW
      rw [valueAt]
      simp only [Eval]
      -- Use actual root as a whole, before unfolding its children.
      change _ ↔ _
      rw [ih _ _ _ hp.1 hW0,ih _ _ _ hp.2 hW1,env_child_val,env_child_val]
      simp only [expandM,Tree.conj,Tree.disj,ValAt,two_exists (basic_facts M H s) H s,
        if_pos rfl,if_neg (one_ne_zero (basic_facts M H s) H s)]
      -- root formula correctness is the old-language evaluation theorem.
      apply or_congr _ Iff.rfl
      exact value_root_sem M H e n s _ (by simp [NoSE,hp]) hW
    | implies p q=>
      simp only [NoSE,Bool.and_eq_true] at hp
      have hn : NoSE (.not p)=true:=hp.1
      have hW0 : (evalEnv M (e.child d .zero) n s).W=M.length (s 1) := hW
      have hW1 : (evalEnv M (e.child d .one) n s).W=M.length (s 1) := hW
      simp only [valueAt,Eval,ih _ _ _ hn hW0,ih _ _ _ hp.2 hW1,env_child_val,expandM,Tree.disj,ValAt,
        two_exists (basic_facts M H s) H s,if_pos rfl,if_neg (one_ne_zero (basic_facts M H s) H s)]
      apply or_congr _ Iff.rfl
      exact value_root_sem M H e n s _ (by simp [NoSE,hp]) hW
    | allLE t p|someLE t p=>
      simp only [NoSE] at hp
      have hW' : ∀ i,(evalEnv M (e.boundChild d) (push i n) s).W=M.length (s 1) := by
        intro i;rw [env_bound_val];exact hW
      simp only [valueAt,Eval,mterm_val,ih _ _ _ hp (hW' _),env_bound_val,valAt_boundChild,expandM,ValAt,
        ←(basic_facts M H s).B11]
      apply or_congr _ Iff.rfl
      exact value_root_sem M H e n s _ hp hW


section Model
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

theorem valAt_interval (u : M.Num→Prop) (d : Nat) (g : MP M) (e : Tree M)
    (hw : MWell g.W g.B d e) (h : ValAt u d g e) :
    M.le g.base g.node∧strict M g.node (M.add g.base (mspan M g.B d)) := by
  induction d generalizing g e with
  | zero=>exact root_insideI F H s _ _ _ _ h.1
  | succ d ih=>
    cases e with
    | atom i|constant p=>exact root_insideI F H s _ _ _ _ h.1
    | not p=>
      rcases h with h|h
      · exact root_insideI F H s _ _ _ _ h.1
      · have hh:=ih (g.child d M.zero) p hw.2 h
        have hi:=pos_of_one_leI F H s _ hw.1
        exact ⟨le_trans F H s _ _ _ (child_loI F H s _ _ _ _).1 hh.1,
          strict_le_trans F H s _ _ _ hh.2 (child_hiI F H s _ _ _ _ hi)⟩
    | all c es|any c es=>
      rcases h with h|⟨i,hi,h⟩
      · exact root_insideI F H s _ _ _ _ h.1
      · have hh:=ih (g.child d i) (es i) (hw.2 i hi) h
        have hi':strict M i g.B:=strict_le_trans F H s _ _ _ hi hw.1
        exact ⟨le_trans F H s _ _ _ (child_loI F H s _ _ _ _).1 hh.1,
          strict_le_trans F H s _ _ _ hh.2 (child_hiI F H s _ _ _ _ hi')⟩

theorem valAt_inside (u : M.Num→Prop) (W B base i y : M.Num) (d : Nat) (p : Tree M)
    (hw : MWell W B d p)
    (h : ValAt u d (mparam M W B (mchild M B d base i) y M.zero M.zero M.zero M.zero) p) :
    InsideI M B d base i y := valAt_interval F H s u d _ p hw h

omit F H s in
theorem valAt_param_fields (u : M.Num→Prop) (W B base y k x c r : M.Num) (d : Nat) (e : Tree M) :
    ValAt u d (mparam M W B base y k x c r) e ↔ ValAt u d (mparam M W B base y M.zero M.zero M.zero M.zero) e := by
  induction d generalizing base e with
  | zero=>rfl
  | succ d ih=>
    cases e with
    | atom i|constant p=>rfl
    | not p=>exact or_congr Iff.rfl (ih _ p)
    | all c es|any c es=>exact or_congr Iff.rfl (exists_congr (fun i=>and_congr Iff.rfl (ih _ (es i))))

theorem valAt_param_root (u : M.Num→Prop) (W B base : M.Num) (d : Nat) (e : Tree M)
    (hw : MWell W B d e) :
    ValAt u d (mparam M W B base base M.zero M.zero M.zero M.zero) e↔e.eval u := by
  cases d with
  | zero=>simp [ValAt,mparam]
  | succ d=>
    cases e with
    | atom i|constant p=>simp [ValAt,mparam]
    | not p=>
      simp only [ValAt,mparam_child]
      constructor
      · rintro (⟨_,h⟩|h)
        · exact h
        · exact False.elim ((root_ne_childI F H s (valAt_inside F H s u W B base M.zero base d p hw.2 h)) rfl)
      · exact fun h=>Or.inl ⟨rfl,h⟩
    | all c es|any c es=>
      simp only [ValAt,mparam_child]
      constructor
      · rintro (⟨_,h⟩|⟨i,hi,h⟩)
        · exact h
        · exact False.elim ((root_ne_childI F H s (valAt_inside F H s u W B base i base d (es i) (hw.2 i hi) h)) rfl)
      · exact fun h=>Or.inl ⟨rfl,h⟩

theorem valAt_not_child (u : M.Num→Prop) (W B base y : M.Num) (d : Nat) (e : Tree M)
    (hI : InsideI M B d base M.zero y) :
    ValAt u (d+1) (mparam M W B base y M.zero M.zero M.zero M.zero) (.not e) ↔
      ValAt u d (mparam M W B (mchild M B d base M.zero) y M.zero M.zero M.zero M.zero) e := by
  simp only [ValAt,mparam_child]
  constructor
  · rintro (⟨h,_⟩|h)
    · exact False.elim ((root_ne_childI F H s hI) h)
    · exact h
  · exact Or.inr

theorem valAt_branch_child (u : M.Num→Prop) (W B base y c i : M.Num) (d : Nat)
    (es : M.Num→Tree M) (p : Prop) (hi : strict M i c)
    (hw : ∀ j,strict M j c→MWell W B d (es j)) (hI : InsideI M B d base i y) :
    ((y=base∧p)∨∃ j,strict M j c∧
        ValAt u d (mparam M W B (mchild M B d base j) y M.zero M.zero M.zero M.zero) (es j)) ↔
      ValAt u d (mparam M W B (mchild M B d base i) y M.zero M.zero M.zero M.zero) (es i) := by
  constructor
  · rintro (⟨h,_⟩|⟨j,hj,h⟩)
    · exact False.elim ((root_ne_childI F H s hI) h)
    · have he:=inside_disjointI F H s B d base i j y hI (valAt_inside F H s u W B base j y d (es j) (hw j hj) h)
      subst j;exact h
  · exact fun h=>Or.inr ⟨i,hi,h⟩

def ValueAgreement (M : Model) (W B base : M.Num) (d : Nat) (e : Tree M) (u a : M.Num→Prop) : Prop :=
  ∀ y,M.le base y→strict M y (M.add base (mspan M B d))→
    (a y↔ValAt u d (mparam M W B base y M.zero M.zero M.zero M.zero) e)

theorem valueAgreement_root (W B base : M.Num) (d : Nat) (e : Tree M) (u a : M.Num→Prop)
    (hw : MWell W B d e) (h : ValueAgreement M W B base d e u a) :
    a base↔e.eval u :=
  (h base (le_refl F _) (root_insideI F H s _ _ _ _ rfl).2).trans (valAt_param_root F H s u W B base d e hw)

theorem valueAgreement_not (W B base : M.Num) (d : Nat) (e : Tree M) (u a : M.Num→Prop)
    (hw : MWell W B (d+1) (.not e)) (h : ValueAgreement M W B base (d+1) (.not e) u a) :
    ValueAgreement M W B (mchild M B d base M.zero) d e u a := by
  intro y hlow hhi
  have hlo:=child_loI F H s B d base M.zero
  have hh:=child_hiI F H s B d base M.zero (pos_of_one_leI F H s _ hw.1)
  exact (h y (le_trans F H s _ _ _ hlo.1 hlow) (strict_le_trans F H s _ _ _ hhi hh)).trans
    (valAt_not_child F H s u W B base y d e ⟨hlow,hhi⟩)

theorem valueAgreement_all (W B base c i : M.Num) (d : Nat) (es : M.Num→Tree M) (u a : M.Num→Prop)
    (hw : MWell W B (d+1) (.all c es)) (hi : strict M i c)
    (h : ValueAgreement M W B base (d+1) (.all c es) u a) :
    ValueAgreement M W B (mchild M B d base i) d (es i) u a := by
  intro y hlow hhi
  have hlo:=child_loI F H s B d base i
  have hh:=child_hiI F H s B d base i (strict_le_trans F H s _ _ _ hi hw.1)
  have hA:=h y (le_trans F H s _ _ _ hlo.1 hlow) (strict_le_trans F H s _ _ _ hhi hh)
  exact hA.trans (valAt_branch_child F H s u W B base y c i d es _ hi hw.2 ⟨hlow,hhi⟩)

theorem valueAgreement_any (W B base c i : M.Num) (d : Nat) (es : M.Num→Tree M) (u a : M.Num→Prop)
    (hw : MWell W B (d+1) (.any c es)) (hi : strict M i c)
    (h : ValueAgreement M W B base (d+1) (.any c es) u a) :
    ValueAgreement M W B (mchild M B d base i) d (es i) u a := by
  intro y hlow hhi
  have hlo:=child_loI F H s B d base i
  have hh:=child_hiI F H s B d base i (strict_le_trans F H s _ _ _ hi hw.1)
  have hA:=h y (le_trans F H s _ _ _ hlo.1 hlow) (strict_le_trans F H s _ _ _ hhi hh)
  exact hA.trans (valAt_branch_child F H s u W B base y c i d es _ hi hw.2 ⟨hlow,hhi⟩)


theorem gateSat_zero (a : M.Num→Prop) (y x c r : M.Num) : GateSatI M a y M.zero x c r ↔ ¬a y := by
  simp [GateSatI,←nv_one F H s,show M.zero=nv M 0 from rfl,nv_eq_iffI F]
theorem gateSat_one (a : M.Num→Prop) (y x c r : M.Num) : GateSatI M a y M.one x c r ↔ a y := by
  simp [GateSatI,←nv_one F H s,show M.zero=nv M 0 from rfl,nv_eq_iffI F]
theorem gateSat_copy (a : M.Num→Prop) (y x c r : M.Num) : GateSatI M a y (nv M 2) x c r ↔ (a y↔a x) := by
  simp [GateSatI,←nv_one F H s,show M.zero=nv M 0 from rfl,nv_eq_iffI F]
theorem gateSat_not (a : M.Num→Prop) (y x c r : M.Num) : GateSatI M a y (nv M 3) x c r ↔ (a y↔¬a x) := by
  simp [GateSatI,←nv_one F H s,show M.zero=nv M 0 from rfl,nv_eq_iffI F]
theorem gateSat_all (a : M.Num→Prop) (y x c r : M.Num) :
    GateSatI M a y (nv M 4) x c r ↔ (a y↔∀ i,strict M i c→a (M.add x (M.mul i r))) := by
  simp [GateSatI,←nv_one F H s,show M.zero=nv M 0 from rfl,nv_eq_iffI F]
theorem gateSat_any (a : M.Num→Prop) (y x c r : M.Num) :
    GateSatI M a y (nv M 5) x c r ↔ (a y↔∃ i,strict M i c∧a (M.add x (M.mul i r))) := by
  simp [GateSatI,←nv_one F H s,show M.zero=nv M 0 from rfl,nv_eq_iffI F]

/- A correct value query on the reserved rectangle satisfies all local
gate equations in the actual model. The input projection is only used
at leaves; the local subtree semantics give every child automatically. -/
set_option maxHeartbeats 4000000 in
theorem valueAgreement_check (W B base : M.Num) (d : Nat) (e : Tree M) (u a : M.Num→Prop)
    (hw : MWell W B d e) (ha : ∀ i,strict M i W→(a i↔u i))
    (h : ValueAgreement M W B base d e u a) :
    MGateCheck M W B base d e a := by
  have hroot:=valueAgreement_root F H s W B base d e u a hw h
  induction d generalizing base e with
  | zero=>
    intro y k x c r hs
    cases e with
    | atom i=>
      rcases hs with ⟨hy,hk,hx,hc,hr⟩
      simp only [mparam] at hy hk hx hc hr
      subst y;subst k;subst x;subst c;subst r
      exact (gateSat_copy F H s a _ _ _ _).mpr (hroot.trans (ha i hw).symm)
    | constant p=>
      rcases hs with ⟨hp,hs⟩|⟨hp,hs⟩
      · rcases hs with ⟨hy,hk,hx,hc,hr⟩
        simp only [mparam] at hy hk hx hc hr
        subst y;subst k;subst x;subst c;subst r
        exact (gateSat_one F H s a _ _ _ _).mpr (hroot.mpr hp)
      · rcases hs with ⟨hy,hk,hx,hc,hr⟩
        simp only [mparam] at hy hk hx hc hr
        subst y;subst k;subst x;subst c;subst r
        exact (gateSat_zero F H s a _ _ _ _).mpr (fun h=>hp (hroot.mp h))
    | not p|all n es|any n es=>exact False.elim hw
  | succ d ih=>
    intro y k x c r hs
    cases e with
    | atom i=>
      rcases hs with ⟨hy,hk,hx,hc,hr⟩
      simp only [mparam] at hy hk hx hc hr
      subst y;subst k;subst x;subst c;subst r
      exact (gateSat_copy F H s a _ _ _ _).mpr (hroot.trans (ha i hw).symm)
    | constant p=>
      rcases hs with ⟨hp,hs⟩|⟨hp,hs⟩
      · rcases hs with ⟨hy,hk,hx,hc,hr⟩
        simp only [mparam] at hy hk hx hc hr
        subst y;subst k;subst x;subst c;subst r
        exact (gateSat_one F H s a _ _ _ _).mpr (hroot.mpr hp)
      · rcases hs with ⟨hy,hk,hx,hc,hr⟩
        simp only [mparam] at hy hk hx hc hr
        subst y;subst k;subst x;subst c;subst r
        exact (gateSat_zero F H s a _ _ _ _).mpr (fun h=>hp (hroot.mp h))
    | not p=>
      have hchild:=valueAgreement_not F H s W B base d p u a hw h
      rcases hs with hs|hs
      · rcases hs with ⟨hy,hk,hx,hc,hr⟩
        simp only [mparam] at hy hk hx hc hr
        subst y;subst k;subst x;subst c;subst r
        have hh:=valueAgreement_root F H s W B _ d p u a hw.2 hchild
        exact (gateSat_not F H s a _ _ _ _).mpr (hroot.trans (not_congr hh).symm)
      · exact ih _ _ hw.2 hchild (valueAgreement_root F H s W B _ d p u a hw.2 hchild) y k x c r hs
    | all n es=>
      have hchild:=fun i hi=>valueAgreement_all F H s W B base n i d es u a hw hi h
      rcases hs with hs|⟨i,hi,hs⟩
      · rcases hs with ⟨hy,hk,hx,hc,hr⟩
        simp only [mparam] at hy hk hx hc hr
        subst y;subst k;subst x;subst c;subst r
        apply (gateSat_all F H s a _ _ _ _).mpr
        apply hroot.trans
        apply forall_congr'
        intro i
        constructor
        · intro hh hi;exact (valueAgreement_root F H s W B _ d (es i) u a (hw.2 i hi) (hchild i hi)).mpr (hh hi)
        · intro hh hi;exact (valueAgreement_root F H s W B _ d (es i) u a (hw.2 i hi) (hchild i hi)).mp (hh hi)
      · exact ih _ _ (hw.2 i hi) (hchild i hi) (valueAgreement_root F H s W B _ d (es i) u a (hw.2 i hi) (hchild i hi)) y k x c r hs
    | any n es=>
      have hchild:=fun i hi=>valueAgreement_any F H s W B base n i d es u a hw hi h
      rcases hs with hs|⟨i,hi,hs⟩
      · rcases hs with ⟨hy,hk,hx,hc,hr⟩
        simp only [mparam] at hy hk hx hc hr
        subst y;subst k;subst x;subst c;subst r
        apply (gateSat_any F H s a _ _ _ _).mpr
        apply hroot.trans
        apply exists_congr
        intro i
        constructor
        · rintro ⟨hi,hh⟩;exact ⟨hi,(valueAgreement_root F H s W B _ d (es i) u a (hw.2 i hi) (hchild i hi)).mpr hh⟩
        · rintro ⟨hi,hh⟩;exact ⟨hi,(valueAgreement_root F H s W B _ d (es i) u a (hw.2 i hi) (hchild i hi)).mp hh⟩
      · exact ih _ _ (hw.2 i hi) (hchild i hi) (valueAgreement_root F H s W B _ d (es i) u a (hw.2 i hi) (hchild i hi)) y k x c r hs


end Model

/-- Free parameters outside the bit binder: B at number 0 and original
native number environment after it. Unknown trace is now supplied at
string index 1; machine and raw input retain indices 0,2. -/
def assignEnv : Env :=
  ⟨fun i=>.var (i+2),.length 1,.var 1,.length 1,.var 0,.zero,.zero,.zero,.zero⟩
def assignMarker (d : Nat) : NTerm := .add (.length 1) (spanT (.var 0) d)
def assignBound (d : Nat) : NTerm := .add (assignMarker d) .one
def assignFormula (d : Nat) (p : Formula) : Formula :=
  .or (.eq (.var 0) (.add (.length 1) (spanT (.var 1) d)))
    (.or (.and (V0.lt (.var 0) (.length 1)) (.bit (.var 0) 1)) (valueAt d assignEnv p))

theorem assignEnv_eval (M : Model) (ν : NEnv M) (s : SEnv M) (B y : M.Num) :
    evalEnv M assignEnv (push y (push B ν)) s=
      ⟨ν,M.length (s 1),B,M.length (s 1),y,M.zero,M.zero,M.zero,M.zero⟩ := by
  rfl

theorem assign_bound_eval (M : Model) (ν : NEnv M) (s : SEnv M) (B : M.Num) (d : Nat) :
    evalTerm M (push B ν) s (assignBound d)=
      suc M (M.add (M.length (s 1)) (mspan M B d)) := by
  simp only [assignBound,assignMarker,evalTerm,mspan_val,push]
  rfl

theorem assignFormula_sem (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (ν : NEnv M) (s : SEnv M) (B y : M.Num) (d : Nat) (p : Formula) (hp : NoSE p=true) :
    let W:=M.length (s 1)
    let e:=expandM M ν W s p
    Eval M (push y (push B ν)) s (assignFormula d p) ↔
      y=M.add W (mspan M B d) ∨ (strict M y W∧M.bit y (s 1)) ∨
      ValAt (fun i=>M.bit i (s 1)) d (mparam M W B W y M.zero M.zero M.zero M.zero) e := by
  dsimp only
  have hv:=valueAt_exact M H d assignEnv (push y (push B ν)) s p hp rfl
  rw [assignEnv_eval] at hv
  unfold assignFormula
  change (y=M.add (M.length (s 1)) (evalTerm M (push y (push B ν)) s (spanT (.var 1) d)) ∨
    (strict M y (M.length (s 1))∧M.bit y (s 1)) ∨ Eval M (push y (push B ν)) s (valueAt d assignEnv p)) ↔ _
  rw [mspan_val,hv]
  change (_ ∨ _ ∨ ValAt _ _ ⟨ν,_,_,_,_,_,_,_,_⟩ _) ↔ _
  exact or_congr Iff.rfl (or_congr Iff.rfl (valAt_updateν _ _ _ (fun _=>M.zero) _).symm)

/-- Exact physical assignment word, generated by literal V0 comprehension.
The final marker is at W+span, after the unshifted trace/gate bits. Both
input agreement and local value agreement are verified over the entire
nonstandard rectangle, not just at standard addresses. -/
theorem represented_values_exist (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (ν : NEnv M) (s : SEnv M) (B : M.Num) (d : Nat) (p : Formula) (hp : NoSE p=true)
    (hw : MWell (M.length (s 1)) B d (expandM M ν (M.length (s 1)) s p)) :
    let W:=M.length (s 1)
    let e:=expandM M ν W s p
    ∃ A : M.Str, M.length A=suc M (M.add W (mspan M B d)) ∧
      (∀ i,strict M i W→(M.bit i A↔M.bit i (s 1))) ∧
      ValueAgreement M W B W d e (fun i=>M.bit i (s 1)) (fun i=>M.bit i A) := by
  dsimp only
  let F:=basic_facts M H s
  let W:=M.length (s 1)
  let e:=expandM M ν W s p
  let marker:=M.add W (mspan M B d)
  obtain ⟨A,hlen,hbit⟩:=(V0.comp_semantics M (assignFormula d p) (assignBound d) (push B ν) s).mp
    (H _ (V0.Axiom.compOf (assignBound d) (assignFormula d p)) (push B ν) s)
  rw [assign_bound_eval] at hlen hbit
  have hm : strict M marker (suc M marker):=(F.B11 marker marker).mp (le_refl F _)
  have hmb : M.bit marker A := (hbit marker hm).mpr ((assignFormula_sem M H ν s B marker d p hp).mpr (Or.inl rfl))
  have hlen' : M.length A=suc M marker := F.B7 _ _ hlen (suc_le_of_strict F _ _ (F.L1 _ _ hmb))
  have hWm : M.le W marker := F.B8 _ _
  have hcoord (i : M.Num) (hi : strict M i marker) :
      M.bit i A ↔ (strict M i W∧M.bit i (s 1))∨
        ValAt (fun j=>M.bit j (s 1)) d (mparam M W B W i M.zero M.zero M.zero M.zero) e := by
    have hi' := strict_le_trans F H s _ _ _ hi hm.1
    have hh:=assignFormula_sem M H ν s B i d p hp
    dsimp only at hh
    rw [hbit i hi',hh]
    have hn : i≠M.add W (mspan M B d) := hi.2
    change (i=marker ∨ (strict M i W ∧ M.bit i (s 1)) ∨ ValAt (fun j=>M.bit j (s 1)) d (mparam M W B W i M.zero M.zero M.zero M.zero) e) ↔ _
    simp [hi.2]
  refine ⟨A,hlen',?_,?_⟩
  · intro i hi
    rw [hcoord i (strict_le_trans F H s _ _ _ hi hWm)]
    constructor
    · rintro (⟨_,hb⟩|h)
      · exact hb
      · have hh:=valAt_interval F H s _ _ _ _ hw h
        exact False.elim (hi.2 (F.B7 _ _ hi.1 hh.1))
    · exact fun hb=>Or.inl ⟨hi,hb⟩
  · intro y hlo hhi
    change M.bit y A↔_
    rw [hcoord y hhi]
    constructor
    · rintro (⟨hbad,_⟩|h)
      · exact False.elim (hbad.2 (F.B7 _ _ hbad.1 hlo))
      · exact h
    · exact Or.inr

/-- Genuine represented reverse extension: every supplied trace yields
a marked assignment string obeying all model-relative local gate equations.
Root truth is equivalent to the actual native (bounded) trace-check
formula. Still no raw parser interpretation is asserted here. -/
theorem represented_native_gate_assignment (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (ν : NEnv M) (s : SEnv M) (B : M.Num) (k : PaperI.Native.Kind)
    (hw : MWell (M.length (s 1)) B (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k))
      (expandM M ν (M.length (s 1)) s (PaperI.RankFormula.validNativeTraceFormula k))) :
    let W:=M.length (s 1)
    let p:=PaperI.RankFormula.validNativeTraceFormula k
    let d:=formulaDepth p
    let e:=expandM M ν W s p
    ∃ A : M.Str, M.length A=suc M (M.add W (mspan M B d)) ∧
      (∀ i,strict M i W→(M.bit i A↔M.bit i (s 1))) ∧
      MGateCheck M W B W d e (fun i=>M.bit i A) ∧
      (M.bit W A↔Eval M ν s p) := by
  dsimp only
  let F:=basic_facts M H s
  obtain ⟨A,hlen,ha,hv⟩:=represented_values_exist M H ν s B _ _ (native_NoSE k) hw
  have hc:=valueAgreement_check F H s _ _ _ _ _ _ _ hw ha hv
  refine ⟨A,hlen,ha,hc,?_⟩
  rw [←replaceTrace_self M s]
  -- only the formula's string environment is replaced; the generated
  -- assignment continues to read the same supplied trace.
  have hh:=gate_root_native_formula H k ν s (s 1) B (fun i=>M.bit i A) ha hw hc
  rw [replaceTrace_self] at hh
  simpa [replaceTrace_self] using hh


/-! Literal model clause records: actual shifted signed variable names and
the same tail arithmetic progression as the emitted descriptor. -/
structure MRec (M : Model) where
  hn : M.Num
  hp : M.Num
  x : M.Num
  step : M.Num
  count : M.Num
  pol : M.Num

def unitI (M : Model) (y p : M.Num) : MRec M := ⟨y,p,M.zero,M.zero,M.zero,M.zero⟩
def pairI (M : Model) (y p x q : M.Num) : MRec M := ⟨y,p,x,M.zero,M.one,q⟩
def rangeI (M : Model) (y p x r c q : M.Num) : MRec M := ⟨y,p,x,r,c,q⟩
def idleI (M : Model) := unitI M M.zero M.zero

noncomputable def gateRecordI (M : Model) (y k x c r j : M.Num) : MRec M :=
  let Y:=M.add y (nv M 2)
  let X:=M.add x (nv M 2)
  let XX:=M.add X (M.mul j r)
  if k=M.zero then if j=M.zero then unitI M Y M.zero else idleI M
  else if k=M.one then if j=M.zero then unitI M Y M.one else idleI M
  else if k=nv M 2 then if j=M.zero then pairI M Y M.zero X M.one
    else if j=M.one then pairI M Y M.one X M.zero else idleI M
  else if k=nv M 3 then if j=M.zero then pairI M Y M.zero X M.zero
    else if j=M.one then pairI M Y M.one X M.one else idleI M
  else if k=nv M 4 then if strict M j c then pairI M Y M.zero XX M.one
    else if j=c then rangeI M Y M.one X r c M.zero else idleI M
  else if k=nv M 5 then if strict M j c then pairI M Y M.one XX M.zero
    else if j=c then rangeI M Y M.zero X r c M.one else idleI M
  else idleI M

def MRecSat (M : Model) (a : M.Num→Prop) (r : MRec M) : Prop :=
  (a r.hn↔r.hp=M.one)∨∃ i,strict M i r.count∧(a (M.add r.x (M.mul i r.step))↔r.pol=M.one)

section RecordSat
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

omit H s in
theorem no_strict_zero (i : M.Num) : ¬strict M i M.zero := by
  intro h;exact h.2 (F.B7 _ _ h.1 (F.B9 _))

theorem strict_one (i : M.Num) : strict M i M.one↔i=M.zero := by
  rw [←nv_one F H s]
  constructor
  · intro h
    obtain ⟨k,hk,he⟩:=numeral_strict_exhaust F i 1 h
    have h0 : k=0 := by omega
    simpa [h0] using he
  · rintro rfl;exact nv_strict F 0 1 (by decide)

omit H s in
theorem unitISat (a : M.Num→Prop) (y p : M.Num) :
    MRecSat M a (unitI M y p)↔(a y↔p=M.one) := by
  simp [MRecSat,unitI,no_strict_zero F]

theorem pairISat (a : M.Num→Prop) (y p x q : M.Num) :
    MRecSat M a (pairI M y p x q)↔((a y↔p=M.one)∨(a x↔q=M.one)) := by
  simp [MRecSat,pairI,strict_one F H s,F.B5,F.B3]

omit F H s in
theorem rangeISat (a : M.Num→Prop) (y p x r c q : M.Num) :
    MRecSat M a (rangeI M y p x r c q)↔
      ((a y↔p=M.one)∨∃ i,strict M i c∧(a (M.add x (M.mul i r))↔q=M.one)) := Iff.rfl

theorem idleISat (a : M.Num→Prop) (ha : ¬a M.zero) : MRecSat M a (idleI M) := by
  rw [idleI,unitISat F];simp [ha,(one_ne_zero F H s).symm]

theorem slot0_inside (B : M.Num) : strict M M.zero (M.add B (nv M 2)) := by
  have h:=nv_strict F 0 2 (by decide)
  exact strict_le_trans F H s _ _ _ h (by rw [add_comm F H s];exact F.B8 _ _)
theorem slot1_inside (B : M.Num) : strict M M.one (M.add B (nv M 2)) := by
  rw [←nv_one F H s]
  exact strict_le_trans F H s _ _ _ (nv_strict F 1 2 (by decide)) (by rw [add_comm F H s];exact F.B8 _ _)
theorem slotC_inside (B c : M.Num) (hc : M.le c B) : strict M c (M.add B (nv M 2)) := by
  exact le_strict_trans F H s _ _ _ hc (by
    have h:=add_strict_left F H s M.zero (nv M 2) B (nv_strict F 0 2 (by decide))
    simpa [F.B3] using h)

def SlotsI (M : Model) (a : M.Num→Prop) (B y k x c r : M.Num) : Prop :=
  ∀ j,strict M j (M.add B (nv M 2))→MRecSat M a (gateRecordI M y k x c r j)

theorem shift_addrI (x j r : M.Num) :
    M.add (M.add x (nv M 2)) (M.mul j r)=M.add (M.add x (M.mul j r)) (nv M 2) := by
  rw [add_assoc F H s,add_assoc F H s,add_comm F H s (nv M 2) (M.mul j r)]

/- Exact Tseitin fixed-slot semantics in arbitrary V0 models, including
unbounded model fan-in, canonical inactive slots, and false dummy 0. -/
set_option maxHeartbeats 4000000 in
theorem slotsI_gate_equivalence (a : M.Num→Prop) (B y k x c r : M.Num)
    (ha : ¬a M.zero) (hk : M.le k (nv M 5)) (hc : M.le c B) :
    SlotsI M a B y k x c r↔GateSatI M (fun i=>a (M.add i (nv M 2))) y k x c r := by
  classical
  have hirr (a : M.Num) : ¬strict M a a := fun h=>h.2 rfl
  obtain ⟨i,hi,rfl⟩:=numeral_exhaust F k 5 hk
  have hcases : i=0∨i=1∨i=2∨i=3∨i=4∨i=5 := by omega
  rcases hcases with h|h|h|h|h|h <;> subst i
  · change SlotsI M a B y M.zero x c r↔GateSatI M _ y M.zero x c r
    rw [gateSat_zero F H s]
    constructor
    · intro h
      have h0:=h M.zero (slot0_inside F H s B)
      simpa [gateRecordI,unitISat F,(one_ne_zero F H s).symm] using h0
    · intro h j hj
      by_cases h0 : j=M.zero
      · simpa [gateRecordI,h0,unitISat F,(one_ne_zero F H s).symm] using h
      · simpa [gateRecordI,h0] using idleISat F H s a ha
  · rw [nv_one F H s,gateSat_one F H s]
    constructor
    · intro h
      have h0:=h M.zero (slot0_inside F H s B)
      simpa [gateRecordI,unitISat F,one_ne_zero F H s] using h0
    · intro h j hj
      by_cases h0 : j=M.zero
      · simpa [gateRecordI,h0,unitISat F,one_ne_zero F H s] using h
      · simpa [gateRecordI,h0,one_ne_zero F H s] using idleISat F H s a ha
  · rw [gateSat_copy F H s]
    have htag : nv M 2≠M.one := by rw [←nv_one F H s];exact nv_ne F 2 1 (by decide)
    have hz : nv M 2≠M.zero := nv_ne F 2 0 (by decide)
    constructor
    · intro h
      have h0:=h M.zero (slot0_inside F H s B)
      have h1:=h M.one (slot1_inside F H s B)
      simp [gateRecordI,htag,hz,one_ne_zero F H s,(one_ne_zero F H s).symm,pairISat F H s] at h0 h1
      constructor
      · intro hy;rcases h0 with hn|hx
        · contradiction
        · exact hx
      · intro hx;rcases h1 with hy|hn
        · exact hy
        · contradiction
    · intro h j hj
      by_cases h0 : j=M.zero
      · simp [gateRecordI,hz,htag,h0,pairISat F H s,(one_ne_zero F H s).symm]
        by_cases hy : a (M.add y (nv M 2))
        · exact Or.inr (h.mp hy)
        · exact Or.inl hy
      · by_cases h1 : j=M.one
        · simp [gateRecordI,hz,htag,h0,h1,pairISat F H s,one_ne_zero F H s,(one_ne_zero F H s).symm]
          by_cases hx : a (M.add x (nv M 2))
          · exact Or.inl (h.mpr hx)
          · exact Or.inr hx
        · simpa [gateRecordI,hz,htag,h0,h1] using idleISat F H s a ha
  · rw [gateSat_not F H s]
    have htag : nv M 3≠M.one := by rw [←nv_one F H s];exact nv_ne F 3 1 (by decide)
    have hz : nv M 3≠M.zero := nv_ne F 3 0 (by decide)
    have h2 : nv M 3≠nv M 2 := nv_ne F 3 2 (by decide)
    constructor
    · intro h
      have h0:=h M.zero (slot0_inside F H s B)
      have h1:=h M.one (slot1_inside F H s B)
      simp [gateRecordI,htag,hz,h2,one_ne_zero F H s,(one_ne_zero F H s).symm,pairISat F H s] at h0 h1
      constructor
      · intro hy;rcases h0 with hn|hx
        · contradiction
        · exact hx
      · intro hx;rcases h1 with hy|hn
        · exact hy
        · contradiction
    · intro h j hj
      by_cases h0 : j=M.zero
      · simp [gateRecordI,hz,htag,h2,h0,pairISat F H s,(one_ne_zero F H s).symm]
        by_cases hy : a (M.add y (nv M 2))
        · exact Or.inr (h.mp hy)
        · exact Or.inl hy
      · by_cases h1 : j=M.one
        · simp [gateRecordI,hz,htag,h2,h0,h1,pairISat F H s,one_ne_zero F H s,(one_ne_zero F H s).symm]
          by_cases hx : a (M.add x (nv M 2))
          · exact Or.inr hx
          · exact Or.inl (h.mpr hx)
        · simpa [gateRecordI,hz,htag,h2,h0,h1] using idleISat F H s a ha
  · rw [gateSat_all F H s]
    have htag : nv M 4≠M.one := by rw [←nv_one F H s];exact nv_ne F 4 1 (by decide)
    have hz : nv M 4≠M.zero := nv_ne F 4 0 (by decide)
    have h2 : nv M 4≠nv M 2 := nv_ne F 4 2 (by decide)
    have h3 : nv M 4≠nv M 3 := nv_ne F 4 3 (by decide)
    constructor
    · intro h
      constructor
      · intro hy i hi
        have hslot:=h i (strict_le_trans F H s _ _ _ hi (slotC_inside F H s B c hc).1)
        simp [gateRecordI,hz,htag,h2,h3,hi,pairISat F H s,(one_ne_zero F H s).symm,shift_addrI F H s,hy] at hslot
        exact hslot
      · intro hAll
        have hs:=h c (slotC_inside F H s B c hc)
        simp [gateRecordI,hz,htag,h2,h3,hirr,rangeISat,(one_ne_zero F H s).symm,shift_addrI F H s] at hs
        rcases hs with hy|⟨i,hi,hn⟩
        · exact hy
        · exact False.elim (hn (hAll i hi))
    · intro h j hj
      by_cases h0 : strict M j c
      · simp [gateRecordI,hz,htag,h2,h3,h0,pairISat F H s,(one_ne_zero F H s).symm,shift_addrI F H s]
        by_cases hy : a (M.add y (nv M 2))
        · exact Or.inr ((h.mp hy) j h0)
        · exact Or.inl hy
      · by_cases h1 : j=c
        · simp [gateRecordI,hz,htag,h2,h3,h0,h1,hirr,rangeISat,(one_ne_zero F H s).symm,shift_addrI F H s]
          by_cases hy : a (M.add y (nv M 2))
          · exact Or.inl hy
          · right
            have hn : ¬ ∀ i,strict M i c→a (M.add (M.add x (M.mul i r)) (nv M 2)) := fun hA=>hy (h.mpr hA)
            by_cases he : ∃ i,strict M i c∧¬a (M.add (M.add x (M.mul i r)) (nv M 2))
            · exact he
            · exfalso;apply hn
              intro i hi;by_cases hb : a (M.add (M.add x (M.mul i r)) (nv M 2))
              · exact hb
              · exact False.elim (he ⟨i,hi,hb⟩)
        · simpa [gateRecordI,hz,htag,h2,h3,h0,h1] using idleISat F H s a ha
  · rw [gateSat_any F H s]
    have htag : nv M 5≠M.one := by rw [←nv_one F H s];exact nv_ne F 5 1 (by decide)
    have hz : nv M 5≠M.zero := nv_ne F 5 0 (by decide)
    have h2 : nv M 5≠nv M 2 := nv_ne F 5 2 (by decide)
    have h3 : nv M 5≠nv M 3 := nv_ne F 5 3 (by decide)
    have h4 : nv M 5≠nv M 4 := nv_ne F 5 4 (by decide)
    constructor
    · intro h
      constructor
      · intro hy
        have hslot:=h c (slotC_inside F H s B c hc)
        simp [gateRecordI,hz,htag,h2,h3,h4,hirr,rangeISat,(one_ne_zero F H s).symm,shift_addrI F H s,hy] at hslot
        exact hslot
      · rintro ⟨i,hi,hb⟩
        have hs:=h i (strict_le_trans F H s _ _ _ hi (slotC_inside F H s B c hc).1)
        simp [gateRecordI,hz,htag,h2,h3,h4,hi,pairISat F H s,(one_ne_zero F H s).symm,shift_addrI F H s,hb] at hs
        exact hs
    · intro h j hj
      by_cases h0 : strict M j c
      · simp [gateRecordI,hz,htag,h2,h3,h4,h0,pairISat F H s,(one_ne_zero F H s).symm,shift_addrI F H s]
        by_cases hx : a (M.add (M.add x (M.mul j r)) (nv M 2))
        · exact Or.inl (h.mpr ⟨j,h0,hx⟩)
        · exact Or.inr hx
      · by_cases h1 : j=c
        · simp [gateRecordI,hz,htag,h2,h3,h4,h0,h1,hirr,rangeISat,(one_ne_zero F H s).symm,shift_addrI F H s]
          by_cases hy : a (M.add y (nv M 2))
          · exact Or.inr (h.mp hy)
          · exact Or.inl hy
        · simpa [gateRecordI,hz,htag,h2,h3,h4,h0,h1] using idleISat F H s a ha


omit H s in
theorem strict_other (a b : M.Num) (h : ¬strict M a b) (hne : a≠b) : strict M b a := by
  rcases F.B10 a b with hab|hba
  · exact False.elim (h ⟨hab,hne⟩)
  · exact ⟨hba,Ne.symm hne⟩

theorem after_one (j : M.Num) (h0 : j≠M.zero) (h1 : j≠M.one) : strict M M.one j := by
  apply strict_other F _ _ _ h1
  intro h
  exact h0 ((strict_one F H s j).mp h)

end RecordSat

def MRecField (M : Model) (L f v : M.Num) (r : MRec M) : Prop :=
  MFieldRaw M L f v r.hn r.hp r.x r.step r.count r.pol

theorem eval_ltI (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) (a b : E) :
    Eval M n s (lt a b d)↔strict M (V M n s d a) (V M n s d b) := Iff.rfl

set_option maxHeartbeats 4000000 in
theorem slotField_semI (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) (d : Nat)
    (L f v y tag x count stride j : E)
    (hL : Stable L d) (hf : Stable f d) (hv : Stable v d) (hy : Stable y d) (_ht : Stable tag d)
    (hx : Stable x d) (hc : Stable count d) (hs : Stable stride d) (hj : Stable j d)
    (hk : M.le (V M n s d tag) (nv M 5)) :
    Eval M n s (slotFieldRel L f v y tag x count stride j d) ↔
      MRecField M (V M n s d L) (V M n s d f) (V M n s d v)
        (gateRecordI M (V M n s d y) (V M n s d tag)
          (V M n s d x) (V M n s d count) (V M n s d stride) (V M n s d j)) := by
  let F:=basic_facts M H s
  have hxx := stable_plus (stable_plus hx (stable_N 2 d)) (stable_times hj hs)
  simp (disch := solve_by_elim [stable_N,stable_zero,stable_one,stable_plus,stable_times]) only
    [slotFieldRel,fixedOr,eval_conj,eval_disj,eval_neg,eval_false,eval_eqE,eval_ltI,
     unitFieldRel,pairFieldRel,idleFieldRel,mrecordField_sem M F,
     mval_plus,mval_times,mval_N,mval_zero,mval_one,or_false]
  generalize he : V M n s d tag=k at hk ⊢
  generalize hjj : V M n s d j=jj
  generalize hcc : V M n s d count=cc
  clear he hjj hcc
  obtain ⟨i,hi,rfl⟩:=numeral_exhaust F k 5 hk
  have hcases : i=0∨i=1∨i=2∨i=3∨i=4∨i=5 := by omega
  rcases hcases with h|h|h|h|h|h <;> subst i
  all_goals simp [gateRecordI,MRecField,unitI,pairI,rangeI,idleI,←nv_one F H s,show M.zero=nv M 0 from rfl,nv_eq_iffI F]
  case inl | inr.inl =>
    by_cases h0 : jj=nv M 0 <;> simp [h0]
  case inr.inr.inl | inr.inr.inr.inl =>
    by_cases h0 : jj=nv M 0
    · have hn : ¬M.le (nv M 1) (nv M 0) := by
        intro h
        exact nv_ne F 1 0 (by decide) (F.B7 _ _ h (nv_le F 0 1 (by decide)))
      simp [h0,hn,nv_eq_iffI F,strict]
    · by_cases h1 : jj=nv M 1
      · simp [h0,h1,nv_eq_iffI F,strict]
      · have hh : strict M (nv M 1) jj := by
          rw [nv_one F H s]
          exact after_one F H s jj h0 (by simpa [nv_one F H s] using h1)
        simp [h0,h1,hh,hh.1,hh.2]
  case inr.inr.inr.inr.inl | inr.inr.inr.inr.inr =>
    by_cases h0 : strict M jj cc
    · have h1 : jj≠cc := h0.2
      have h2 : ¬strict M cc jj := fun h=>h0.2 (F.B7 _ _ h0.1 h.1)
      simp [h0,h1,h2]
    · by_cases h1 : jj=cc
      · subst jj;simp [strict]
      · have h2:=strict_other F jj cc h0 h1
        simp [h0,h1,h2]


theorem mspec_tag_count {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
    (d : Nat) (g : MP M) (e : Tree M) (hw : MWell g.W g.B d e) (h : mspec d g e) :
    M.le g.tag (nv M 5) ∧ M.le g.count g.B := by
  have hz : M.le M.zero (nv M 5) := F.B9 _
  have h1 : M.le M.one (nv M 5) := by rw [←nv_one F H s];exact nv_le F 1 5 (by decide)
  induction d generalizing g e with
  | zero=>
    cases e with
    | atom i=>
      rcases h with ⟨_,hk,_,hc,_⟩
      rw [hk,hc];exact ⟨nv_le F 2 5 (by decide),F.B9 _⟩
    | constant p=>
      rcases h with ⟨_,h⟩|⟨_,h⟩ <;> rcases h with ⟨_,hk,_,hc,_⟩ <;> rw [hk,hc]
      · exact ⟨h1,F.B9 _⟩
      · exact ⟨hz,F.B9 _⟩
    | not p|all c es|any c es=>exact False.elim hw
  | succ d ih=>
    cases e with
    | atom i=>
      rcases h with ⟨_,hk,_,hc,_⟩
      rw [hk,hc];exact ⟨nv_le F 2 5 (by decide),F.B9 _⟩
    | constant p=>
      rcases h with ⟨_,h⟩|⟨_,h⟩ <;> rcases h with ⟨_,hk,_,hc,_⟩ <;> rw [hk,hc]
      · exact ⟨h1,F.B9 _⟩
      · exact ⟨hz,F.B9 _⟩
    | not p=>
      rcases h with h|h
      · rcases h with ⟨_,hk,_,hc,_⟩
        rw [hk,hc];exact ⟨nv_le F 3 5 (by decide),F.B9 _⟩
      · exact ih (g.child d M.zero) p hw.2 h
    | all n es=>
      rcases h with h|⟨i,hi,h⟩
      · rcases h with ⟨_,hk,_,hc,_⟩
        rw [hk,hc];exact ⟨nv_le F 4 5 (by decide),hw.1⟩
      · exact ih (g.child d i) (es i) (hw.2 i hi) h
    | any n es=>
      rcases h with h|⟨i,hi,h⟩
      · rcases h with ⟨_,hk,_,hc,_⟩
        rw [hk,hc];exact ⟨le_refl F _,hw.1⟩
      · exact ih (g.child d i) (es i) (hw.2 i hi) h

def MSlotsCheck (M : Model) (W B base : M.Num) (d : Nat) (e : Tree M) (a : M.Num→Prop) : Prop :=
  ∀ y k x c r,mspec d (mparam M W B base y k x c r) e→SlotsI M a B y k x c r

theorem slotsCheck_iff {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
    (W B base : M.Num) (d : Nat) (e : Tree M) (a : M.Num→Prop)
    (hw : MWell W B d e) (ha : ¬a M.zero) :
    MSlotsCheck M W B base d e a↔MGateCheck M W B base d e (fun i=>a (M.add i (nv M 2))) := by
  constructor
  · intro h y k x c r hg
    obtain ⟨hk,hc⟩:=mspec_tag_count F H s d _ e hw hg
    exact (slotsI_gate_equivalence F H s a B y k x c r ha hk hc).mp (h y k x c r hg)
  · intro h y k x c r hg
    obtain ⟨hk,hc⟩:=mspec_tag_count F H s d _ e hw hg
    exact (slotsI_gate_equivalence F H s a B y k x c r ha hk hc).mpr (h y k x c r hg)

def shiftAssignFormula : Formula :=
  .or (.eq (.var 0) (.add (.var 1) (C 2)))
    (.someLE (.var 1) (.and (V0.lt (.var 0) (.var 2))
      (.and (.eq (.var 1) (.add (.var 0) (C 2))) (.bit (.var 0) 0))))
def shiftAssignBound : NTerm := .add (.add (.var 0) (C 2)) .one

/-- Shift a represented assignment into the literal CNF variable layout:
dummy variables 0,1 are false; the final marker is exactly after the
shifted raw bits. This is a single actual V0 comprehension. -/
theorem shifted_assignment_exists (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (A : M.Str) (m : M.Num) :
    ∃ V : M.Str,M.length V=suc M (M.add m (nv M 2)) ∧ ¬M.bit M.zero V ∧ ¬M.bit M.one V ∧
      ∀ i,strict M i m→(M.bit (M.add i (nv M 2)) V↔M.bit i A) := by
  let s : SEnv M:=fun _=>A
  let n : NEnv M:=fun _=>m
  let F:=basic_facts M H s
  let marker:=M.add m (nv M 2)
  have hsem (j : M.Num) : Eval M (push j n) s shiftAssignFormula↔
      j=marker∨∃ i,M.le i m∧strict M i m∧j=M.add i (nv M 2)∧M.bit i A := by
    simp [shiftAssignFormula,Eval,evalTerm,push,V0.lt,mval_C,s,n,marker,strict,and_assoc]
  obtain ⟨V,hlen,hbit⟩:=(V0.comp_semantics M shiftAssignFormula shiftAssignBound n s).mp
    (H _ (V0.Axiom.compOf shiftAssignBound shiftAssignFormula) n s)
  have hbound : evalTerm M n s shiftAssignBound=suc M marker := by
    simp [shiftAssignBound,evalTerm,mval_C,marker,n,suc]
  rw [hbound] at hlen hbit
  have hm : strict M marker (suc M marker):=(F.B11 marker marker).mp (le_refl F _)
  have hb:=(hbit marker hm).mpr ((hsem marker).mpr (Or.inl rfl))
  have hlen':=F.B7 _ _ hlen (suc_le_of_strict F _ _ (F.L1 _ _ hb))
  have hzero : strict M M.zero marker := slot0_inside F H s m
  have hone : strict M M.one marker := slot1_inside F H s m
  have hcoord (j : M.Num) (hj : strict M j marker) :
      M.bit j V↔∃ i,strict M i m∧j=M.add i (nv M 2)∧M.bit i A := by
    rw [hbit j (strict_le_trans F H s _ _ _ hj hm.1),hsem j]
    simp only [hj.2,false_or]
    constructor
    · rintro ⟨i,_,hi,he,hb⟩;exact ⟨i,hi,he,hb⟩
    · rintro ⟨i,hi,he,hb⟩;exact ⟨i,hi.1,hi,he,hb⟩
  have h2le (i : M.Num) : M.le (nv M 2) (M.add i (nv M 2)) := by
    rw [add_comm F H s];exact F.B8 _ _
  refine ⟨V,hlen',?_,?_,?_⟩
  · intro h
    obtain ⟨i,hi,he,hb⟩:=(hcoord M.zero hzero).mp h
    have hh:=h2le i
    rw [←he] at hh
    exact nv_ne F 2 0 (by decide) (F.B7 _ _ hh (F.B9 _))
  · intro h
    obtain ⟨i,hi,he,hb⟩:=(hcoord M.one hone).mp h
    have hh:=h2le i
    rw [←he,←nv_one F H s] at hh
    exact nv_ne F 2 1 (by decide) (F.B7 _ _ hh (nv_le F 1 2 (by decide)))
  · intro i hi
    have hi' : strict M (M.add i (nv M 2)) marker := by
      unfold marker
      rw [add_comm F H s i (nv M 2),add_comm F H s m (nv M 2)]
      exact add_strict_left F H s _ _ _ hi
    rw [hcoord _ hi']
    constructor
    · rintro ⟨j,hj,he,hb⟩
      have he' := add_cancel_right F H s _ _ _ he
      exact he'.symm ▸ hb
    · exact fun hb=>⟨i,hi,rfl,hb⟩

/-- A represented native trace extends to an actual represented shifted
assignment satisfying every model-relative shifted signed-clause slot,
with the correct root bit, exact assignment width and false dummies. -/
theorem represented_native_slots_assignment (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (ν : NEnv M) (s : SEnv M) (B : M.Num) (k : PaperI.Native.Kind)
    (hw : MWell (M.length (s 1)) B (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k))
      (expandM M ν (M.length (s 1)) s (PaperI.RankFormula.validNativeTraceFormula k))) :
    let W:=M.length (s 1)
    let p:=PaperI.RankFormula.validNativeTraceFormula k
    let d:=formulaDepth p
    let e:=expandM M ν W s p
    ∃ V : M.Str,M.length V=suc M (M.add (M.add W (mspan M B d)) (nv M 2)) ∧
      ¬M.bit M.zero V∧¬M.bit M.one V ∧
      (∀ i,strict M i W→(M.bit (M.add i (nv M 2)) V↔M.bit i (s 1))) ∧
      MSlotsCheck M W B W d e (fun i=>M.bit i V) ∧
      (M.bit (M.add W (nv M 2)) V↔Eval M ν s p) := by
  dsimp only
  let F:=basic_facts M H s
  let W:=M.length (s 1)
  let p:=PaperI.RankFormula.validNativeTraceFormula k
  let d:=formulaDepth p
  let e:=expandM M ν W s p
  let m:=M.add W (mspan M B d)
  obtain ⟨A,hlen,ha,hv⟩:=represented_values_exist M H ν s B d p (native_NoSE k) hw
  obtain ⟨V,hl,h0,h1,hshift⟩:=shifted_assignment_exists M H A m
  have hWm : M.le W m := F.B8 _ _
  have hv' : ValueAgreement M W B W d e (fun i=>M.bit i (s 1)) (fun i=>M.bit (M.add i (nv M 2)) V) :=
    fun i hi hj=>(hshift i hj).trans (hv i hi hj)
  have ha' : ∀ i,strict M i W→(M.bit (M.add i (nv M 2)) V↔M.bit i (s 1)) :=
    fun i hi=>(hshift i (strict_le_trans F H s _ _ _ hi hWm)).trans (ha i hi)
  have hcheck :=valueAgreement_check F H s W B W d e _ _ hw ha' hv'
  refine ⟨V,hl,h0,h1,ha',(slotsCheck_iff F H s W B W d e _ hw h0).mpr hcheck,?_⟩
  have hh:=gate_root_native_formula H k ν s (s 1) B (fun i=>M.bit (M.add i (nv M 2)) V) ha' hw hcheck
  rwa [replaceTrace_self] at hh


def GateExistsI (M : Model) (W B D y : M.Num) (d : Nat) (e : Tree M) : Prop :=
  ∃ k,M.le k (nv M 5)∧∃ x,M.le x D∧∃ c,M.le c D∧∃ r,M.le r D∧
    mspec d (mparam M W B W y k x c r) e

def NodeFieldI (M : Model) (W B D L y j f v : M.Num) (d : Nat) (e : Tree M) : Prop :=
  (∃ k,M.le k (nv M 5)∧∃ x,M.le x D∧∃ c,M.le c D∧∃ r,M.le r D∧
    mspec d (mparam M W B W y k x c r) e∧MRecField M L f v (gateRecordI M y k x c r j))∨
  (¬GateExistsI M W B D y d e∧MRecField M L f v (idleI M))

set_option maxHeartbeats 4000000 in
theorem hasGate_semI (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (d z : Nat) (p : Formula) (hp : NoSE p=true) (ν : Nat→E)
    (W B node D : E) (n : NEnv M) (s : SEnv M)
    (hν : ∀ i,Stable (ν i) z) (hW : Stable W z) (hB : Stable B z) (hn : Stable node z) (hD : Stable D z)
    (act : E→E→E→E→P) (R : M.Num→M.Num→M.Num→M.Num→Prop)
    (ha : ∀ k x c r,M.le k (nv M 5)→
      (Eval M (push r (push c (push x (push k n)))) s
        (act (boundVar z) (boundVar (z+1)) (boundVar (z+2)) (boundVar (z+3)) (z+4)) ↔ R k x c r)) :
    Eval M n s (hasGate d p ν W B node D act z) ↔
      ∃ k,M.le k (nv M 5)∧∃ x,M.le x (V M n s z D)∧∃ c,M.le c (V M n s z D)∧∃ r,M.le r (V M n s z D)∧
        mspec d (mparam M (V M n s z W) (V M n s z B) (V M n s z W) (V M n s z node) k x c r)
          (expandM M (fun i=>V M n s z (ν i)) (V M n s z W) s p) ∧ R k x c r := by
  simp only [hasGate,eval_ex,eval_conj,mGateRel_sem M H _ _ _ hp,mval_N,shift_stable hD,
    stable_vals_2 hD,stable_vals_3 hD,stable_vals_4 hB,stable_vals_4 hW,stable_vals_4 hn,
    stable_vals_4 (hν _),stable_vals_3 (stable_boundVar z),stable_vals_2 (stable_boundVar (z+1)),
    shift_stable (stable_boundVar (z+2)),val_boundVar]
  constructor
  · rintro ⟨k,hk,x,hx,c,hc,r,hr,hgate,hact⟩
    exact ⟨k,hk,x,hx,c,hc,r,hr,hgate,(ha k x c r hk).mp hact⟩
  · rintro ⟨k,hk,x,hx,c,hc,r,hr,hgate,hact⟩
    exact ⟨k,hk,x,hx,c,hc,r,hr,hgate,(ha k x c r hk).mpr hact⟩

set_option maxHeartbeats 4000000 in
theorem nodeField_semI (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (d z : Nat) (p : Formula) (hp : NoSE p=true) (ν : Nat→E)
    (W B L D y j f v : E) (n : NEnv M) (s : SEnv M)
    (hν : ∀ i,Stable (ν i) z) (hW : Stable W z) (hB : Stable B z) (hL : Stable L z)
    (hD : Stable D z) (hy : Stable y z) (hj : Stable j z) (hf : Stable f z) (hv : Stable v z) :
    Eval M n s (nodeFieldRel d p ν W B L D y j f v z) ↔
      NodeFieldI M (V M n s z W) (V M n s z B) (V M n s z D) (V M n s z L)
        (V M n s z y) (V M n s z j) (V M n s z f) (V M n s z v) d
        (expandM M (fun i=>V M n s z (ν i)) (V M n s z W) s p) := by
  let F:=basic_facts M H s
  have ha : ∀ k x c r,M.le k (nv M 5)→
    (Eval M (push r (push c (push x (push k n)))) s
      (slotFieldRel L f v y (boundVar z) (boundVar (z+1)) (boundVar (z+2)) (boundVar (z+3)) j (z+4)) ↔
      MRecField M (V M n s z L) (V M n s z f) (V M n s z v)
        (gateRecordI M (V M n s z y) k x c r (V M n s z j))) := by
    intro k x c r hk
    have htag : V M (push r (push c (push x (push k n)))) s (z+4) (boundVar z)=k := by
      rw [stable_vals_3 (stable_boundVar z),val_boundVar]
    rw [slotField_semI M H _ _ _ _ _ _ _ _ _ _ _ _ (stable_weaken hL (by omega)) (stable_weaken hf (by omega))
      (stable_weaken hv (by omega)) (stable_weaken hy (by omega))
      (stable_weaken (stable_boundVar z) (by omega))
      (stable_weaken (stable_boundVar (z+1)) (by omega))
      (stable_weaken (stable_boundVar (z+2)) (by omega))
      (stable_boundVar (z+3)) (stable_weaken hj (by omega)) (by rw [htag];exact hk)]
    simp only [stable_vals_4 hL,stable_vals_4 hf,stable_vals_4 hv,stable_vals_4 hy,stable_vals_4 hj,htag,
      stable_vals_2 (stable_boundVar (z+1)),shift_stable (stable_boundVar (z+2)),val_boundVar]
  have hb : ∀ k x c r,M.le k (nv M 5)→
    (Eval M (push r (push c (push x (push k n)))) s .truth↔True) := by intros;rfl
  have hA:=hasGate_semI M H d z p hp ν W B y D n s hν hW hB hy hD
    (fun k x c r=>slotFieldRel L f v y k x c r j)
    (fun k x c r=>MRecField M (V M n s z L) (V M n s z f) (V M n s z v)
      (gateRecordI M (V M n s z y) k x c r (V M n s z j))) ha
  have hB':=hasGate_semI M H d z p hp ν W B y D n s hν hW hB hy hD
    (fun _ _ _ _=>fun _=>.truth) _ hb
  rw [nodeFieldRel,eval_disj,hA,eval_conj,eval_neg,hB']
  simp only [NodeFieldI,GateExistsI,and_true,idleFieldRel,unitFieldRel,
    mrecordField_sem M F _ _ _ _ _ _ _ _ _ _ _ _ hL hf hv (stable_zero _) (stable_zero _) (stable_zero _) (stable_zero _) (stable_zero _) (stable_zero _),
    mval_zero,MRecField,idleI,unitI]

/-- Model-relative node descriptor field choice is total and unique,
once every candidate clause record satisfies its explicit capacity.
Inactive slots use a genuine false-unit record. -/
theorem nodeField_total_uniqueI (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (s : SEnv M) (W B D L y j f : M.Num) (d : Nat) (e : Tree M)
    (hw : MWell W B d e) (hf : strict M f (nv M 8))
    (hcap : ∀ r : MRec M,(r=idleI M∨∃ k x c u,
        M.le k (nv M 5)∧M.le x D∧M.le c D∧M.le u D∧
        mspec d (mparam M W B W y k x c u) e∧r=gateRecordI M y k x c u j)→
      M.le (M.add (recordBodyI M r.hn (prefixBoundI M r.x r.step r.count)) (nv M 6)) L) :
    ∃ v,NodeFieldI M W B D L y j f v d e∧∀ v',NodeFieldI M W B D L y j f v' d e→v'=v := by
  let F:=basic_facts M H s
  by_cases he : GateExistsI M W B D y d e
  · obtain ⟨k,hk,x,hx,c,hc,r,hr,hs⟩:=he
    let R:=gateRecordI M y k x c r j
    obtain ⟨v,hv,huniq⟩:=mfield_total_unique F H s L f R.hn R.hp R.x R.step R.count R.pol hf
      (hcap R (Or.inr ⟨k,x,c,r,hk,hx,hc,hr,hs,rfl⟩))
    refine ⟨v,Or.inl ⟨k,hk,x,hx,c,hc,r,hr,hs,hv⟩,?_⟩
    rintro v' (⟨k',hk',x',hx',c',hc',r',hr',hs',hv'⟩|⟨hn,hv'⟩)
    · obtain ⟨ha,hb,hc,hd⟩:=mspec_unique F H s W B W y k x c r k' x' c' r' d e hw hs hs'
      subst k';subst x';subst c';subst r'
      exact huniq v' hv'
    · exact False.elim (hn ⟨k,hk,x,hx,c,hc,r,hr,hs⟩)
  · let R:=idleI M
    obtain ⟨v,hv,huniq⟩:=mfield_total_unique F H s L f R.hn R.hp R.x R.step R.count R.pol hf
      (hcap R (Or.inl rfl))
    refine ⟨v,Or.inr ⟨he,hv⟩,?_⟩
    rintro v' (⟨k,hk,x,hx,c,hc,r,hr,hs,hv'⟩|⟨hn,hv'⟩)
    · exact False.elim (he ⟨k,hk,x,hx,c,hc,r,hr,hs⟩)
    · exact huniq v' hv'


def realRowsI (M : Model) (B : M.Num) (d : Nat) := M.mul (mspan M B d) (M.add B (nv M 2))
def rowsI (M : Model) (B : M.Num) (d : Nat) := M.add (realRowsI M B d) (nv M 2)
def RowFieldI (M : Model) (W B D L row f v : M.Num) (d : Nat) (e : Tree M) : Prop :=
  (∃ off,strict M off (mspan M B d)∧∃ j,M.le j (suc M B)∧
    row=M.add (M.mul off (M.add B (nv M 2))) j∧NodeFieldI M W B D L (M.add W off) j f v d e)∨
  (row=realRowsI M B d∧MRecField M L f v (unitI M (M.add W (nv M 2)) M.one))∨
  (row=suc M (realRowsI M B d)∧MRecField M L f v
    (pairI M (suc M (M.add W (mspan M B d))) M.one (suc M (M.add W (mspan M B d))) M.zero))

theorem mval_spanE (M : Model) (n : NEnv M) (s : SEnv M) (z d : Nat) (a : E) :
    V M n s z (spanE a d)=mspan M (V M n s z a) d := mspan_val M n s _ _
theorem mval_succ (M : Model) (n : NEnv M) (s : SEnv M) (z : Nat) (a : E) :
    V M n s z (succ a)=suc M (V M n s z a) := rfl

set_option maxHeartbeats 4000000 in
theorem rowField_semI (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (d z : Nat) (p : Formula) (hp : NoSE p=true) (ν : Nat→E)
    (W B L D row f v : E) (n : NEnv M) (s : SEnv M)
    (hν : ∀ i,Stable (ν i) z) (hW : Stable W z) (hB : Stable B z) (hL : Stable L z)
    (hD : Stable D z) (hr : Stable row z) (hf : Stable f z) (hv : Stable v z) :
    Eval M n s (rowFieldRel d p ν W B L D row f v z) ↔
      RowFieldI M (V M n s z W) (V M n s z B) (V M n s z D) (V M n s z L)
        (V M n s z row) (V M n s z f) (V M n s z v) d
        (expandM M (fun i=>V M n s z (ν i)) (V M n s z W) s p) := by
  let F:=basic_facts M H s
  have hnode : ∀ i j : M.Num,
    Eval M (push j (push i n)) s
      (nodeFieldRel d p ν W B L D (plus W (boundVar z)) (boundVar (z+1)) f v (z+2)) ↔
      NodeFieldI M (V M n s z W) (V M n s z B) (V M n s z D) (V M n s z L)
        (M.add (V M n s z W) i) j (V M n s z f) (V M n s z v) d
        (expandM M (fun i=>V M n s z (ν i)) (V M n s z W) s p) := by
    intro i j
    have hh:=nodeField_semI M H d (z+2) p hp ν W B L D (plus W (boundVar z)) (boundVar (z+1)) f v
      (push j (push i n)) s (fun i=>stable_weaken (hν i) (by omega)) (stable_weaken hW (by omega))
      (stable_weaken hB (by omega)) (stable_weaken hL (by omega)) (stable_weaken hD (by omega))
      (stable_plus (stable_weaken hW (by omega)) (stable_weaken (stable_boundVar z) (by omega)))
      (stable_boundVar (z+1)) (stable_weaken hf (by omega)) (stable_weaken hv (by omega))
    rw [hh]
    simp only [stable_vals_2 hW,stable_vals_2 hB,stable_vals_2 hL,stable_vals_2 hD,stable_vals_2 hf,stable_vals_2 hv,
      stable_vals_2 (hν _),mval_plus,shift_stable (stable_boundVar z),val_boundVar]
  unfold rowFieldRel
  change Eval M n s (fixedOr [
      existsN (spanE B d) fun off=>conj (lt off (spanE B d))
        (existsN (succ B) fun j=>conj (eq row (plus (times off (plus B (N 2))) j))
          (nodeFieldRel d p ν W B L D (plus W off) j f v)),
      conj (eq row (realRows W B d)) (unitFieldRel L f v (plus W (N 2)) one),
      conj (eq row (succ (realRows W B d)))
        (pairFieldRel L f v (plus (plus W (spanE B d)) one) one (plus (plus W (spanE B d)) one) zero)] z) ↔ _
  have hlast:=stable_plus (stable_plus hW (stable_span hB d)) (stable_one z)
  simp (disch := solve_by_elim [stable_zero,stable_one,stable_N,stable_plus,stable_times]) only
      [fixedOr,eval_ex,eval_conj,eval_disj,eval_eqE,eval_ltI,eval_false,or_false,
       hnode,unitFieldRel,pairFieldRel,mrecordField_sem M F,
       mval_spanE,shift_stable hB,shift_stable (stable_span hB d),mval_succ,mval_plus,mval_times,mval_N,mval_zero,mval_one,
       stable_vals_2 hr,stable_vals_2 hB,shift_stable (stable_boundVar z),val_boundVar,
       realRows,RowFieldI,MRecField,unitI,pairI,realRowsI,suc]
  constructor
  · rintro (⟨i,_,hi,j,hj,he,hp⟩|h|h)
    · exact Or.inl ⟨i,hi,j,hj,he,hp⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro (⟨i,hi,j,hj,he,hp⟩|h|h)
    · exact Or.inl ⟨i,hi.1,hi,j,hj,he,hp⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

def tableAddrI (M : Model) (D row f v : M.Num) :=
  M.add (M.mul (M.add (M.mul row (nv M 8)) f) (suc M D)) v
def TableCoordinateI (M : Model) (W B D L j : M.Num) (d : Nat) (e : Tree M) : Prop :=
  j=M.mul (M.mul (rowsI M B d) (nv M 8)) (suc M D)∨
  ∃ row,strict M row (rowsI M B d)∧∃ f,M.le f (nv M 7)∧∃ v,M.le v D∧
    j=tableAddrI M D row f v∧RowFieldI M W B D L row f v d e

set_option maxHeartbeats 4000000 in
theorem tableBit_semI (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (d z : Nat) (p : Formula) (hp : NoSE p=true) (ν : Nat→E)
    (W B L D j : E) (n : NEnv M) (s : SEnv M)
    (hν : ∀ i,Stable (ν i) z) (hW : Stable W z) (hB : Stable B z) (hL : Stable L z)
    (hD : Stable D z) (hj : Stable j z) :
    Eval M n s (acquireBitRel d p ν W B L D j z) ↔
      TableCoordinateI M (V M n s z W) (V M n s z B) (V M n s z D) (V M n s z L) (V M n s z j) d
        (expandM M (fun i=>V M n s z (ν i)) (V M n s z W) s p) := by
  have hrow : ∀ i f v : M.Num,
    Eval M (push v (push f (push i n))) s
      (rowFieldRel d p ν W B L D (boundVar z) (boundVar (z+1)) (boundVar (z+2)) (z+3)) ↔
      RowFieldI M (V M n s z W) (V M n s z B) (V M n s z D) (V M n s z L) i f v d
        (expandM M (fun i=>V M n s z (ν i)) (V M n s z W) s p) := by
    intro i f v
    have hh:=rowField_semI M H d (z+3) p hp ν W B L D (boundVar z) (boundVar (z+1)) (boundVar (z+2))
      (push v (push f (push i n))) s (fun j=>stable_weaken (hν j) (by omega))
      (stable_weaken hW (by omega)) (stable_weaken hB (by omega))
      (stable_weaken hL (by omega)) (stable_weaken hD (by omega))
      (stable_weaken (stable_boundVar z) (by omega))
      (stable_weaken (stable_boundVar (z+1)) (by omega)) (stable_boundVar (z+2))
    rw [hh]
    simp only [stable_vals_3 hW,stable_vals_3 hB,stable_vals_3 hL,stable_vals_3 hD,stable_vals_3 (hν _),
      stable_vals_2 (stable_boundVar z),shift_stable (stable_boundVar (z+1)),val_boundVar]
  simp only [acquireBitRel,eval_disj,eval_eqE,eval_ex,eval_conj,eval_ltI,
    tableMarker,tableRows,realRows,fieldAddr,mval_succ,mval_plus,mval_times,mval_N,mval_spanE,
    shift_stable hB,stable_vals_2 hD,stable_vals_3 hD,stable_vals_3 hj,stable_vals_2 (stable_boundVar z),
    shift_stable (stable_boundVar (z+1)),val_boundVar,TableCoordinateI,rowsI,realRowsI,tableAddrI]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨r,_,hr,f,hf,v,hv,he,hp⟩
    exact ⟨r,hr,f,hf,v,hv,he,(hrow r f v).mp hp⟩
  · rintro ⟨r,hr,f,hf,v,hv,he,hp⟩
    exact ⟨r,hr.1,hr,f,hf,v,hv,he,(hrow r f v).mpr hp⟩


theorem tableCoord_insideI {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
    (B D row f v : M.Num) (d : Nat)
    (hr : strict M row (rowsI M B d)) (hf : strict M f (nv M 8)) (hv : M.le v D) :
    strict M (tableAddrI M D row f v) (M.mul (M.mul (rowsI M B d) (nv M 8)) (suc M D)) := by
  have h1:=rect_inside_general F H s row row f (nv M 8) (le_refl F _) hf
  have h2:=mul_mono F H s _ _ (nv M 8) (suc_le_of_strict F _ _ hr)
  have h3:=strict_le_trans F H s _ _ _ h1 h2
  let q:=M.add (M.mul row (nv M 8)) f
  have h4:=rect_inside_general F H s q q v (suc M D) (le_refl F _) ((F.B11 v D).mp hv)
  exact strict_le_trans F H s _ _ _ h4 (mul_mono F H s _ _ _ (suc_le_of_strict F _ _ h3))

theorem tableCoordinate_fieldI {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
    (W B D L row f v : M.Num) (d : Nat) (e : Tree M)
    (hr : strict M row (rowsI M B d)) (hf : M.le f (nv M 7)) (hv : M.le v D) :
    TableCoordinateI M W B D L (tableAddrI M D row f v) d e↔RowFieldI M W B D L row f v d e := by
  constructor
  · rintro (h|⟨i,hi,g,hg,w,hw,he,hfield⟩)
    · exact False.elim ((tableCoord_insideI F H s B D row f v d hr ((F.B11 f (nv M 7)).mp hf) hv).2 h)
    · unfold tableAddrI at he
      obtain ⟨h1,h2⟩:=rect_unique_general F H s _ _ _ _ _ ((F.B11 v D).mp hv) ((F.B11 w D).mp hw) he
      obtain ⟨h3,h4⟩:=rect_unique_general F H s _ _ _ _ _ ((F.B11 f (nv M 7)).mp hf) ((F.B11 g (nv M 7)).mp hg) h1
      subst i;subst g;subst w
      exact hfield
  · intro h
    exact Or.inr ⟨row,hr,f,hf,v,hv,rfl,h⟩

theorem nativeTable_model_sem (M : Model) (H : FullFormula.Satisfies M V0.Axiom)
    (k : PaperI.Native.Kind) (n : NEnv M) (s : SEnv M) :
    let p:=PaperI.RankFormula.validNativeTraceFormula k
    let d:=formulaDepth p
    Eval M n s (nativeTableFormula k) ↔
      TableCoordinateI M (n 5) (n 6) (n 8) (n 7) (n 0) d
        (expandM M (fun i=>n (if i=0 then 1 else if i=1 then 2 else if i=2 then 3 else 4)) (n 5) s p) := by
  dsimp only
  have hh:=tableBit_semI M H (formulaDepth (PaperI.RankFormula.validNativeTraceFormula k)) 0
    (PaperI.RankFormula.validNativeTraceFormula k) (native_NoSE k) nativeν
    (free 5) (free 6) (free 7) (free 8) (free 0) n s
    (fun i=>nativeν_stable i 0) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _)
  rw [nativeTableFormula,hh]
  simp only [val_free,Nat.zero_add]
  have he : (fun i=>V M n s 0 (nativeν i)) =
      (fun i=>n (if i=0 then 1 else if i=1 then 2 else if i=2 then 3 else 4)) := by
    funext i;unfold nativeν
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  rw [he]


#print axioms replaceTrace_self
#print axioms valAt_const
#print axioms valAt_atom
#print axioms valAt_updateν
#print axioms valAt_boundChild
#print axioms value_root_sem
#print axioms valueAt_exact
#print axioms valAt_interval
#print axioms valAt_inside
#print axioms valAt_param_fields
#print axioms valAt_param_root
#print axioms valAt_not_child
#print axioms valAt_branch_child
#print axioms valueAgreement_root
#print axioms valueAgreement_not
#print axioms valueAgreement_all
#print axioms valueAgreement_any
#print axioms gateSat_zero
#print axioms gateSat_one
#print axioms gateSat_copy
#print axioms gateSat_not
#print axioms gateSat_all
#print axioms gateSat_any
#print axioms valueAgreement_check
#print axioms assignEnv_eval
#print axioms assign_bound_eval
#print axioms assignFormula_sem
#print axioms represented_values_exist
#print axioms represented_native_gate_assignment
#print axioms no_strict_zero
#print axioms strict_one
#print axioms unitISat
#print axioms pairISat
#print axioms rangeISat
#print axioms idleISat
#print axioms slot0_inside
#print axioms slot1_inside
#print axioms slotC_inside
#print axioms shift_addrI
#print axioms slotsI_gate_equivalence
#print axioms strict_other
#print axioms after_one
#print axioms eval_ltI
#print axioms slotField_semI
#print axioms mspec_tag_count
#print axioms slotsCheck_iff
#print axioms shifted_assignment_exists
#print axioms represented_native_slots_assignment
#print axioms hasGate_semI
#print axioms nodeField_semI
#print axioms nodeField_total_uniqueI
#print axioms mval_spanE
#print axioms mval_succ
#print axioms rowField_semI
#print axioms tableBit_semI
#print axioms tableCoord_insideI
#print axioms tableCoordinate_fieldI
#print axioms nativeTable_model_sem

end PaperI.PrefixAssignment
