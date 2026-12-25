import TwoSortedSemantics

/-! Literal two-sort first-order syntax and natural deduction. This module
extends the existing bounded formula language, with independently bound
number and string de Bruijn variables. Theory axioms are syntactic
parameters; soundness is proved by induction on the literal derivation.
No arithmetic proof/model axioms are installed in Lean. -/
namespace ATG.TwoSorted
universe u v

def renameTerm (nr sr : Nat → Nat) : NTerm → NTerm
  | .var i => .var (nr i)
  | .zero => .zero
  | .one => .one
  | .add a b => .add (renameTerm nr sr a) (renameTerm nr sr b)
  | .mul a b => .mul (renameTerm nr sr a) (renameTerm nr sr b)
  | .length i => .length (sr i)

theorem eval_renameTerm (M : Model) (nr sr : Nat → Nat) (n : NEnv M) (s : SEnv M)
    (t : NTerm) : evalTerm M n s (renameTerm nr sr t) =
      evalTerm M (n ∘ nr) (s ∘ sr) t := by
  induction t <;> simp_all [renameTerm, evalTerm, Function.comp_def]

abbrev NSub := Nat → NTerm
abbrev SSub := Nat → Nat

def subTerm (ns : NSub) (ss : SSub) : NTerm → NTerm
  | .var i => ns i
  | .zero => .zero
  | .one => .one
  | .add a b => .add (subTerm ns ss a) (subTerm ns ss b)
  | .mul a b => .mul (subTerm ns ss a) (subTerm ns ss b)
  | .length i => .length (ss i)

def subNEnv (M : Model) (n : NEnv M) (s : SEnv M) (ns : NSub) : NEnv M :=
  fun i => evalTerm M n s (ns i)

def subSEnv (M : Model) (s : SEnv M) (ss : SSub) : SEnv M := s ∘ ss

theorem eval_subTerm (M : Model) (ns : NSub) (ss : SSub) (n : NEnv M) (s : SEnv M)
    (t : NTerm) : evalTerm M n s (subTerm ns ss t) =
      evalTerm M (subNEnv M n s ns) (subSEnv M s ss) t := by
  induction t <;> simp_all [subTerm, evalTerm, subNEnv, subSEnv, Function.comp_def]

def liftNN (ns : NSub) : NSub
  | 0 => .var 0
  | i+1 => renameTerm Nat.succ id (ns i)

def liftSN (ns : NSub) : NSub := fun i => renameTerm id Nat.succ (ns i)
def liftSS (ss : SSub) : SSub
  | 0 => 0
  | i+1 => (ss i)+1

theorem sub_pushN (M : Model) (n : NEnv M) (s : SEnv M) (x : M.Num) (ns : NSub) :
    subNEnv M (push x n) s (liftNN ns) = push x (subNEnv M n s ns) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp [subNEnv, liftNN, push, eval_renameTerm, Function.comp_def]

theorem sub_pushSN (M : Model) (n : NEnv M) (s : SEnv M) (x : M.Str) (ns : NSub) :
    subNEnv M n (push x s) (liftSN ns) = subNEnv M n s ns := by
  funext i
  simp [subNEnv, liftSN, eval_renameTerm, Function.comp_def, push]

theorem sub_pushSS (M : Model) (s : SEnv M) (x : M.Str) (ss : SSub) :
    subSEnv M (push x s) (liftSS ss) = push x (subSEnv M s ss) := by
  funext i
  cases i <;> rfl

/-- Capture-avoiding substitution in the actual existing bounded syntax. -/
def subBound (ns : NSub) (ss : SSub) : Formula → Formula
  | .falsum => .falsum
  | .truth => .truth
  | .eq a b => .eq (subTerm ns ss a) (subTerm ns ss b)
  | .strEq i j => .strEq (ss i) (ss j)
  | .le a b => .le (subTerm ns ss a) (subTerm ns ss b)
  | .bit a j => .bit (subTerm ns ss a) (ss j)
  | .not p => .not (subBound ns ss p)
  | .and p q => .and (subBound ns ss p) (subBound ns ss q)
  | .or p q => .or (subBound ns ss p) (subBound ns ss q)
  | .implies p q => .implies (subBound ns ss p) (subBound ns ss q)
  | .allLE t p => .allLE (subTerm ns ss t) (subBound (liftNN ns) ss p)
  | .someLE t p => .someLE (subTerm ns ss t) (subBound (liftNN ns) ss p)

theorem eval_subBound (M : Model) (p : Formula) :
    ∀ (ns : NSub) (ss : SSub) (n : NEnv M) (s : SEnv M),
    Eval M n s (subBound ns ss p) ↔ Eval M (subNEnv M n s ns) (subSEnv M s ss) p := by
  induction p with
  | falsum | truth | eq | strEq | le | bit =>
    intros; simp [subBound, Eval, eval_subTerm, subSEnv, Function.comp_def]
  | not p ih => intros; simp [subBound, Eval, ih]
  | and p q ihp ihq | or p q ihp ihq | implies p q ihp ihq =>
    intros; simp [subBound, Eval, ihp, ihq]
  | allLE t p ih | someLE t p ih =>
    intro ns ss n s
    simp [subBound, Eval, eval_subTerm, ih, sub_pushN]

/-- Full two-sort FOL formula; the actual bounded formulas remain a literal
subsyntax (not unspecified semantic predicates). Full binders use distinct
de Bruijn indices for numbers and strings. -/
inductive FullFormula where
  | bounded : Formula → FullFormula
  | falsum : FullFormula
  | truth : FullFormula
  | and : FullFormula → FullFormula → FullFormula
  | or : FullFormula → FullFormula → FullFormula
  | implies : FullFormula → FullFormula → FullFormula
  | not : FullFormula → FullFormula
  | allN : FullFormula → FullFormula
  | someN : FullFormula → FullFormula
  | allS : FullFormula → FullFormula
  | someS : FullFormula → FullFormula
  deriving Repr

namespace FullFormula

def Holds (M : Model) (n : NEnv M) (s : SEnv M) : FullFormula → Prop
  | .bounded p => Eval M n s p
  | .falsum => False
  | .truth => True
  | .and p q => Holds M n s p ∧ Holds M n s q
  | .or p q => Holds M n s p ∨ Holds M n s q
  | .implies p q => Holds M n s p → Holds M n s q
  | .not p => ¬ Holds M n s p
  | .allN p => ∀ x : M.Num, Holds M (push x n) s p
  | .someN p => ∃ x : M.Num, Holds M (push x n) s p
  | .allS p => ∀ x : M.Str, Holds M n (push x s) p
  | .someS p => ∃ x : M.Str, Holds M n (push x s) p

def subst (ns : NSub) (ss : SSub) : FullFormula → FullFormula
  | .bounded p => .bounded (subBound ns ss p)
  | .falsum => .falsum
  | .truth => .truth
  | .and p q => .and (subst ns ss p) (subst ns ss q)
  | .or p q => .or (subst ns ss p) (subst ns ss q)
  | .implies p q => .implies (subst ns ss p) (subst ns ss q)
  | .not p => .not (subst ns ss p)
  | .allN p => .allN (subst (liftNN ns) ss p)
  | .someN p => .someN (subst (liftNN ns) ss p)
  | .allS p => .allS (subst (liftSN ns) (liftSS ss) p)
  | .someS p => .someS (subst (liftSN ns) (liftSS ss) p)

theorem holds_subst (M : Model) (p : FullFormula) :
    ∀ (ns : NSub) (ss : SSub) (n : NEnv M) (s : SEnv M),
      Holds M n s (subst ns ss p) ↔
      Holds M (subNEnv M n s ns) (subSEnv M s ss) p := by
  induction p with
  | bounded p => intros; simp [subst, Holds, eval_subBound]
  | falsum | truth => intros; rfl
  | not p ih => intros; simp [subst, Holds, ih]
  | and p q ihp ihq | or p q ihp ihq | implies p q ihp ihq =>
    intros; simp [subst, Holds, ihp, ihq]
  | allN p ih | someN p ih =>
    intros; simp [subst, Holds, ih, sub_pushN]
  | allS p ih | someS p ih =>
    intros; simp [subst, Holds, ih, sub_pushSN, sub_pushSS]

def weakN (p : FullFormula) := subst (fun i => .var (i+1)) id p
def weakS (p : FullFormula) := subst .var Nat.succ p
def instN (p : FullFormula) (t : NTerm) := subst (push t NTerm.var) id p
def instS (p : FullFormula) (i : Nat) := subst .var (push i id) p

theorem holds_weakN (M : Model) (p : FullFormula) (n : NEnv M) (s : SEnv M) (x : M.Num) :
    Holds M (push x n) s (weakN p) ↔ Holds M n s p := by
  rw [weakN, holds_subst]
  rfl

theorem holds_weakS (M : Model) (p : FullFormula) (n : NEnv M) (s : SEnv M) (x : M.Str) :
    Holds M n (push x s) (weakS p) ↔ Holds M n s p := by
  rw [weakS, holds_subst]
  rfl

theorem holds_instN (M : Model) (p : FullFormula) (n : NEnv M) (s : SEnv M) (t : NTerm) :
    Holds M n s (instN p t) ↔ Holds M (push (evalTerm M n s t) n) s p := by
  rw [instN, holds_subst]
  have h : subNEnv M n s (push t NTerm.var) = push (evalTerm M n s t) n := by
    funext i; cases i <;> rfl
  rw [h]
  rfl

theorem holds_instS (M : Model) (p : FullFormula) (n : NEnv M) (s : SEnv M) (i : Nat) :
    Holds M n s (instS p i) ↔ Holds M n (push (s i) s) p := by
  rw [instS, holds_subst]
  have h : subSEnv M s (push i id) = push (s i) s := by
    funext j; cases j <;> rfl
  rw [h]
  rfl

def eqN (a b : NTerm) : FullFormula := .bounded (.eq a b)
def eqS (i j : Nat) : FullFormula := .bounded (.strEq i j)

/-- Eliminate the bounded quantifier notation to the full logic, keeping
bound evaluation outside its binder by literal renaming. -/
def expand : Formula → FullFormula
  | .falsum => .falsum
  | .truth => .truth
  | .eq a b => .bounded (.eq a b)
  | .strEq i j => .bounded (.strEq i j)
  | .le a b => .bounded (.le a b)
  | .bit a i => .bounded (.bit a i)
  | .not p => .not (expand p)
  | .and p q => .and (expand p) (expand q)
  | .or p q => .or (expand p) (expand q)
  | .implies p q => .implies (expand p) (expand q)
  | .allLE t p => .allN (.implies
      (.bounded (.le (.var 0) (renameTerm Nat.succ id t))) (expand p))
  | .someLE t p => .someN (.and
      (.bounded (.le (.var 0) (renameTerm Nat.succ id t))) (expand p))

theorem holds_expand (M : Model) (p : Formula) :
    ∀ (n : NEnv M) (s : SEnv M), Holds M n s (expand p) ↔ Eval M n s p := by
  induction p with
  | falsum | truth | eq | strEq | le | bit => intros; rfl
  | not p ih => intros; simp [expand, Holds, Eval, ih]
  | and p q ihp ihq | or p q ihp ihq | implies p q ihp ihq =>
    intros; simp [expand, Holds, Eval, ihp, ihq]
  | allLE t p ih | someLE t p ih =>
    intros; simp [expand, Holds, Eval, evalTerm, eval_renameTerm, Function.comp_def, push, ih]

abbrev Theory := FullFormula → Prop

def Satisfies (M : Model) (T : Theory) : Prop :=
  ∀ p, T p → ∀ n s, Holds M n s p

def ContextHolds (M : Model) (n : NEnv M) (s : SEnv M) (Γ : List FullFormula) : Prop :=
  ∀ p, p ∈ Γ → Holds M n s p

theorem ctx_cons (M : Model) (n : NEnv M) (s : SEnv M) (Γ : List FullFormula)
    (p : FullFormula) (h : Holds M n s p) (hΓ : ContextHolds M n s Γ) :
    ContextHolds M n s (p::Γ) := by
  intro q hq
  rcases List.mem_cons.mp hq with h' | h'
  · subst q; exact h
  · exact hΓ q h'

theorem ctx_weakN (M : Model) (n : NEnv M) (s : SEnv M) (Γ : List FullFormula)
    (hΓ : ContextHolds M n s Γ) (x : M.Num) :
    ContextHolds M (push x n) s (Γ.map weakN) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact (holds_weakN M p n s x).2 (hΓ p hp)

theorem ctx_weakS (M : Model) (n : NEnv M) (s : SEnv M) (Γ : List FullFormula)
    (hΓ : ContextHolds M n s Γ) (x : M.Str) :
    ContextHolds M n (push x s) (Γ.map weakS) := by
  intro q hq
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
  exact (holds_weakS M p n s x).2 (hΓ p hp)

/-- Classical natural deduction with literal syntax. There is no premise
testing semantic entailment in this inductive proof relation. Theory axioms
are a fixed set of syntactic formulas usable in arbitrary environments.
Variable generalization is represented by capture-avoiding context shift,
not by a semantic freshness assumption. -/
inductive Derives (T : Theory) : List FullFormula → FullFormula → Prop where
  | hyp {Γ p} : p ∈ Γ → Derives T Γ p
  | axiomOf {Γ p} : T p → Derives T Γ p
  | weakening {Γ Δ p} : (∀ q, q ∈ Γ → q ∈ Δ) → Derives T Γ p → Derives T Δ p
  | truthI {Γ} : Derives T Γ .truth
  | falseE {Γ p} : Derives T Γ .falsum → Derives T Γ p
  | andI {Γ p q} : Derives T Γ p → Derives T Γ q → Derives T Γ (.and p q)
  | andEL {Γ p q} : Derives T Γ (.and p q) → Derives T Γ p
  | andER {Γ p q} : Derives T Γ (.and p q) → Derives T Γ q
  | orIL {Γ p q} : Derives T Γ p → Derives T Γ (.or p q)
  | orIR {Γ p q} : Derives T Γ q → Derives T Γ (.or p q)
  | orE {Γ p q r} : Derives T Γ (.or p q) →
      Derives T (p::Γ) r → Derives T (q::Γ) r → Derives T Γ r
  | impI {Γ p q} : Derives T (p::Γ) q → Derives T Γ (.implies p q)
  | impE {Γ p q} : Derives T Γ (.implies p q) → Derives T Γ p → Derives T Γ q
  | notI {Γ p} : Derives T (p::Γ) .falsum → Derives T Γ (.not p)
  | notE {Γ p} : Derives T Γ (.not p) → Derives T Γ p → Derives T Γ .falsum
  | classicalE {Γ p} : Derives T (p.not::Γ) .falsum → Derives T Γ p
  | allNI {Γ p} : Derives T (Γ.map weakN) p → Derives T Γ (.allN p)
  | allNE {Γ p} (t : NTerm) : Derives T Γ (.allN p) → Derives T Γ (instN p t)
  | someNI {Γ p} (t : NTerm) : Derives T Γ (instN p t) → Derives T Γ (.someN p)
  | someNE {Γ p q} : Derives T Γ (.someN p) →
      Derives T (p::Γ.map weakN) (weakN q) → Derives T Γ q
  | allSI {Γ p} : Derives T (Γ.map weakS) p → Derives T Γ (.allS p)
  | allSE {Γ p} (i : Nat) : Derives T Γ (.allS p) → Derives T Γ (instS p i)
  | someSI {Γ p} (i : Nat) : Derives T Γ (instS p i) → Derives T Γ (.someS p)
  | someSE {Γ p q} : Derives T Γ (.someS p) →
      Derives T (p::Γ.map weakS) (weakS q) → Derives T Γ q
  | eqNI {Γ} (t : NTerm) : Derives T Γ (eqN t t)
  | eqNE {Γ} {a b : NTerm} (p : FullFormula) :
      Derives T Γ (eqN a b) → Derives T Γ (instN p a) → Derives T Γ (instN p b)
  | eqSI {Γ} (i : Nat) : Derives T Γ (eqS i i)
  | eqSE {Γ} {i j : Nat} (p : FullFormula) :
      Derives T Γ (eqS i j) → Derives T Γ (instS p i) → Derives T Γ (instS p j)
  | boundedUnfold {Γ p} : Derives T Γ (.bounded p) → Derives T Γ (expand p)
  | boundedFold {Γ p} : Derives T Γ (expand p) → Derives T Γ (.bounded p)

/-- Enlarging the literal axiom set preserves a derivation. -/
theorem derives_mono {T U : Theory} (hTU : ∀ p, T p → U p)
    {Γ : List FullFormula} {p : FullFormula} (d : Derives T Γ p) :
    Derives U Γ p := by
  induction d with
  | hyp h => exact .hyp h
  | axiomOf h => exact .axiomOf (hTU _ h)
  | weakening h _ ih => exact .weakening h ih
  | truthI => exact .truthI
  | falseE _ ih => exact .falseE ih
  | andI _ _ ih iq => exact .andI ih iq
  | andEL _ ih => exact .andEL ih
  | andER _ ih => exact .andER ih
  | orIL _ ih => exact .orIL ih
  | orIR _ ih => exact .orIR ih
  | orE _ _ _ ih ip iq => exact .orE ih ip iq
  | impI _ ih => exact .impI ih
  | impE _ _ ih iq => exact .impE ih iq
  | notI _ ih => exact .notI ih
  | notE _ _ ih iq => exact .notE ih iq
  | classicalE _ ih => exact .classicalE ih
  | allNI _ ih => exact .allNI ih
  | allNE t _ ih => exact .allNE t ih
  | someNI t _ ih => exact .someNI t ih
  | someNE _ _ ih iq => exact .someNE ih iq
  | allSI _ ih => exact .allSI ih
  | allSE i _ ih => exact .allSE i ih
  | someSI i _ ih => exact .someSI i ih
  | someSE _ _ ih iq => exact .someSE ih iq
  | eqNI t => exact .eqNI t
  | eqNE p _ _ ih iq => exact .eqNE p ih iq
  | eqSI i => exact .eqSI i
  | eqSE p _ _ ih iq => exact .eqSE p ih iq
  | boundedUnfold _ ih => exact .boundedUnfold ih
  | boundedFold _ ih => exact .boundedFold ih

def Supported (T : Theory) (Γ : List FullFormula) (p : FullFormula) : Prop :=
  ∃ L : List FullFormula, (∀ q ∈ L, T q) ∧ Derives (fun q => q ∈ L) Γ p

private theorem support_merge {T : Theory} {Γ Δ : List FullFormula} {p q : FullFormula}
    (h : Supported T Γ p) (k : Supported T Δ q) :
    ∃ L : List FullFormula, (∀ f ∈ L, T f) ∧
      Derives (fun f => f ∈ L) Γ p ∧ Derives (fun f => f ∈ L) Δ q := by
  obtain ⟨L,hL,hd⟩ := h
  obtain ⟨K,hK,kd⟩ := k
  refine ⟨L++K, ?_, derives_mono (fun _ h => List.mem_append.mpr (Or.inl h)) hd,
    derives_mono (fun _ h => List.mem_append.mpr (Or.inr h)) kd⟩
  intro f hf
  rcases List.mem_append.mp hf with hl | hk
  · exact hL f hl
  · exact hK f hk

private theorem support_map {T : Theory} {Γ Δ : List FullFormula} {p q : FullFormula}
    (h : Supported T Γ p)
    (f : ∀ U, Derives U Γ p → Derives U Δ q) : Supported T Δ q := by
  obtain ⟨L,hL,hd⟩ := h
  exact ⟨L,hL,f _ hd⟩

private theorem support_map2 {T : Theory} {Γ Δ Ξ : List FullFormula} {p q r : FullFormula}
    (h : Supported T Γ p) (k : Supported T Δ q)
    (f : ∀ U, Derives U Γ p → Derives U Δ q → Derives U Ξ r) :
    Supported T Ξ r := by
  obtain ⟨L,hL,hd,kd⟩ := support_merge h k
  exact ⟨L,hL,f _ hd kd⟩

/-- Every genuine derivation uses only finitely many of its syntactic axiom
set. This is an actual proof-theoretic finite-support theorem, not an
axiom of abstract deductive closure. -/
theorem derives_finite_support {T : Theory} {Γ : List FullFormula} {p : FullFormula}
    (d : Derives T Γ p) : Supported T Γ p := by
  induction d with
  | hyp h => exact ⟨[],by simp,.hyp h⟩
  | axiomOf h => exact ⟨[_],by simpa,.axiomOf (by simp)⟩
  | weakening h _ ih => exact support_map ih (fun _ hd => .weakening h hd)
  | truthI => exact ⟨[],by simp,.truthI⟩
  | falseE _ ih => exact support_map ih (fun _ hd => .falseE hd)
  | andI _ _ ih iq => exact support_map2 ih iq (fun _ hd kd => .andI hd kd)
  | andEL _ ih => exact support_map ih (fun _ hd => .andEL hd)
  | andER _ ih => exact support_map ih (fun _ hd => .andER hd)
  | orIL _ ih => exact support_map ih (fun _ hd => .orIL hd)
  | orIR _ ih => exact support_map ih (fun _ hd => .orIR hd)
  | orE _ _ _ ih ip iq =>
    obtain ⟨L,hL,hd,pd⟩ := support_merge ih ip
    obtain ⟨K,hK,qd⟩ := iq
    refine ⟨L++K,?_,.orE
      (derives_mono (fun _ h => List.mem_append.mpr (Or.inl h)) hd)
      (derives_mono (fun _ h => List.mem_append.mpr (Or.inl h)) pd)
      (derives_mono (fun _ h => List.mem_append.mpr (Or.inr h)) qd)⟩
    intro f hf
    rcases List.mem_append.mp hf with hl | hk
    · exact hL f hl
    · exact hK f hk
  | impI _ ih => exact support_map ih (fun _ hd => .impI hd)
  | impE _ _ ih iq => exact support_map2 ih iq (fun _ hd kd => .impE hd kd)
  | notI _ ih => exact support_map ih (fun _ hd => .notI hd)
  | notE _ _ ih iq => exact support_map2 ih iq (fun _ hd kd => .notE hd kd)
  | classicalE _ ih => exact support_map ih (fun _ hd => .classicalE hd)
  | allNI _ ih => exact support_map ih (fun _ hd => .allNI hd)
  | allNE t _ ih => exact support_map ih (fun _ hd => .allNE t hd)
  | someNI t _ ih => exact support_map ih (fun _ hd => .someNI t hd)
  | someNE _ _ ih iq => exact support_map2 ih iq (fun _ hd kd => .someNE hd kd)
  | allSI _ ih => exact support_map ih (fun _ hd => .allSI hd)
  | allSE i _ ih => exact support_map ih (fun _ hd => .allSE i hd)
  | someSI i _ ih => exact support_map ih (fun _ hd => .someSI i hd)
  | someSE _ _ ih iq => exact support_map2 ih iq (fun _ hd kd => .someSE hd kd)
  | eqNI t => exact ⟨[],by simp,.eqNI t⟩
  | eqNE p _ _ ih iq => exact support_map2 ih iq (fun _ hd kd => .eqNE p hd kd)
  | eqSI i => exact ⟨[],by simp,.eqSI i⟩
  | eqSE p _ _ ih iq => exact support_map2 ih iq (fun _ hd kd => .eqSE p hd kd)
  | boundedUnfold _ ih => exact support_map ih (fun _ hd => .boundedUnfold hd)
  | boundedFold _ ih => exact support_map ih (fun _ hd => .boundedFold hd)

/-- Soundness of every actual derivation, for arbitrary model satisfying
the literal syntactic theory. No arithmetic or proof theory of M assumed. -/
theorem sound {T : Theory} {Γ : List FullFormula} {p : FullFormula}
    (d : Derives T Γ p) (M : Model) (hT : Satisfies M T) :
    ∀ n s, ContextHolds M n s Γ → Holds M n s p := by
  induction d with
  | hyp hp => intro n s hΓ; exact hΓ _ hp
  | axiomOf hp => intro n s _; exact hT _ hp n s
  | weakening hin _ ih => intro n s hΓ; exact ih n s (fun q hq => hΓ q (hin q hq))
  | truthI => intros; exact True.intro
  | falseE _ ih => intro n s hΓ; exact False.elim (ih n s hΓ)
  | andI _ _ ihp ihq => intro n s hΓ; exact ⟨ihp n s hΓ,ihq n s hΓ⟩
  | andEL _ ih => intro n s hΓ; exact (ih n s hΓ).1
  | andER _ ih => intro n s hΓ; exact (ih n s hΓ).2
  | orIL _ ih => intro n s hΓ; exact Or.inl (ih n s hΓ)
  | orIR _ ih => intro n s hΓ; exact Or.inr (ih n s hΓ)
  | orE _ _ _ ih ihp ihq =>
    intro n s hΓ
    rcases ih n s hΓ with hp | hq
    · exact ihp n s (ctx_cons _ _ _ _ _ hp hΓ)
    · exact ihq n s (ctx_cons _ _ _ _ _ hq hΓ)
  | impI _ ih => intro n s hΓ hp; exact ih n s (ctx_cons _ _ _ _ _ hp hΓ)
  | impE _ _ ihp ihq => intro n s hΓ; exact ihp n s hΓ (ihq n s hΓ)
  | notI _ ih => intro n s hΓ hp; exact ih n s (ctx_cons _ _ _ _ _ hp hΓ)
  | notE _ _ ihp ihq => intro n s hΓ; exact ihp n s hΓ (ihq n s hΓ)
  | classicalE _ ih =>
    intro n s hΓ
    exact Classical.byContradiction fun hc => ih n s (ctx_cons _ _ _ _ _ hc hΓ)
  | allNI _ ih => intro n s hΓ x; exact ih (push x n) s (ctx_weakN _ _ _ _ hΓ x)
  | allNE t _ ih => intro n s hΓ; exact (holds_instN _ _ _ _ t).2 (ih n s hΓ _)
  | someNI t _ ih =>
    intro n s hΓ; exact ⟨evalTerm M n s t,(holds_instN _ _ _ _ t).1 (ih n s hΓ)⟩
  | someNE _ _ ih ihq =>
    intro n s hΓ
    obtain ⟨x,hx⟩ := ih n s hΓ
    exact (holds_weakN _ _ n s x).1
      (ihq (push x n) s (ctx_cons _ _ _ _ _ hx (ctx_weakN _ _ _ _ hΓ x)))
  | allSI _ ih => intro n s hΓ x; exact ih n (push x s) (ctx_weakS _ _ _ _ hΓ x)
  | allSE i _ ih => intro n s hΓ; exact (holds_instS _ _ _ _ i).2 (ih n s hΓ _)
  | someSI i _ ih =>
    intro n s hΓ; exact ⟨s i,(holds_instS _ _ _ _ i).1 (ih n s hΓ)⟩
  | someSE _ _ ih ihq =>
    intro n s hΓ
    obtain ⟨x,hx⟩ := ih n s hΓ
    exact (holds_weakS _ _ n s x).1
      (ihq n (push x s) (ctx_cons _ _ _ _ _ hx (ctx_weakS _ _ _ _ hΓ x)))
  | eqNI t => intros; rfl
  | eqNE r _ _ ihe ihp =>
    intro n s hΓ
    have he := ihe n s hΓ
    change evalTerm M n s _ = evalTerm M n s _ at he
    apply (holds_instN _ r n s _).2
    rw [← he]
    exact (holds_instN _ r n s _).1 (ihp n s hΓ)
  | eqSI i => intros; rfl
  | eqSE r _ _ ihe ihp =>
    intro n s hΓ
    have he := ihe n s hΓ
    change s _ = s _ at he
    apply (holds_instS _ r n s _).2
    rw [← he]
    exact (holds_instS _ r n s _).1 (ihp n s hΓ)
  | boundedUnfold _ ih => intro n s hΓ; exact (holds_expand _ _ _ _).2 (ih n s hΓ)
  | boundedFold _ ih => intro n s hΓ; exact (holds_expand _ _ _ _).1 (ih n s hΓ)

def Provable (T : Theory) (p : FullFormula) : Prop := Derives T [] p

theorem theorem_sound {T : Theory} {p : FullFormula} (d : Provable T p)
    (M : Model) (hT : Satisfies M T) (n : NEnv M) (s : SEnv M) :
    Holds M n s p :=
  sound d M hT n s (by intro q h; simp at h)

/-- A literal model falsifying a sentence rules out an ordinary derivation,
not just a postulated notion of theoremhood. -/
theorem countermodel_nonproof {T : Theory} {p : FullFormula}
    (M : Model) (hT : Satisfies M T) (n : NEnv M) (s : SEnv M)
    (hfalse : ¬ Holds M n s p) : ¬ Provable T p :=
  fun d => hfalse (theorem_sound d M hT n s)

/-- Two-model independence for this actual calculus. The contexts are empty;
the two models may have different universes and valuations. -/
theorem actual_independence {T : Theory} {p : FullFormula}
    (M N : Model) (hM : Satisfies M T) (hN : Satisfies N T)
    (nm : NEnv M) (sm : SEnv M) (nn : NEnv N) (sn : SEnv N)
    (hm : Holds M nm sm p) (hn : ¬ Holds N nn sn p) :
    ¬ Provable T p ∧ ¬ Provable T (.not p) :=
  ⟨countermodel_nonproof N hN nn sn hn,
    fun d => theorem_sound d M hM nm sm hm⟩

/-- Finite support implies genuine finite-stage collection for any
monotone sequence of literal theory axiom sets. -/
theorem finite_stage_support (T : Nat → Theory)
    (hm : ∀ i j, i ≤ j → ∀ p, T i p → T j p)
    (L : List FullFormula) (h : ∀ p ∈ L, ∃ i, T i p) :
    ∃ i, ∀ p ∈ L, T i p := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a as ih =>
    obtain ⟨i,hi⟩ := h a (by simp)
    obtain ⟨j,hj⟩ := ih (fun p hp => h p (by simp [hp]))
    refine ⟨max i j,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hm i _ (Nat.le_max_left ..) _ hi
    · exact hm j _ (Nat.le_max_right ..) _ (hj p hp)

theorem directed_union_provable (T : Nat → Theory)
    (hm : ∀ i j, i ≤ j → ∀ q, T i q → T j q) (p : FullFormula) :
    Provable (fun q => ∃ i, T i q) p ↔ ∃ i, Provable (T i) p := by
  constructor
  · intro d
    obtain ⟨L,hL,hd⟩ := derives_finite_support d
    obtain ⟨i,hi⟩ := finite_stage_support T hm L hL
    exact ⟨i, derives_mono hi hd⟩
  · rintro ⟨i,hd⟩
    exact derives_mono (fun _ h => ⟨i,h⟩) hd


#print axioms holds_subst
#print axioms holds_weakN
#print axioms holds_weakS
#print axioms holds_instN
#print axioms holds_instS
#print axioms holds_expand
#print axioms ctx_cons
#print axioms ctx_weakN
#print axioms ctx_weakS
#print axioms derives_mono
#print axioms support_merge
#print axioms support_map
#print axioms support_map2
#print axioms derives_finite_support
#print axioms sound
#print axioms theorem_sound
#print axioms countermodel_nonproof
#print axioms actual_independence
#print axioms finite_stage_support
#print axioms directed_union_provable
end FullFormula
#print axioms eval_renameTerm
#print axioms eval_subTerm
#print axioms sub_pushN
#print axioms sub_pushSN
#print axioms sub_pushSS
#print axioms eval_subBound
end ATG.TwoSorted
