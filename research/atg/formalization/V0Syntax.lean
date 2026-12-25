import TwoSortedProof

/-! Literal 2-BASIC and bounded comprehension syntax in the shared
two-sorted old language. Source: Nguyen and Cook, "The Complexity of Proving
the Discrete Jordan Curve Theorem", Figure 1 and Section 2.2 (2-BASIC,
Sigma^B_0-COMP); https://www.cs.utexas.edu/~tocl/a/438nguyen.pdf#page=6.
Axiom formulas use de Bruijn free number indices x=0,y=1 and string X=0,Y=1.
Their open universal closure is the model interpretation. -/
namespace ATG.TwoSorted.V0
open FullFormula

def x : NTerm := .var 0
def y : NTerm := .var 1
def succ (t : NTerm) : NTerm := .add t .one
def lt (a b : NTerm) : Formula := .and (.le a b) (.not (.eq a b))
def iffB (p q : Formula) : Formula := .and (.implies p q) (.implies q p)

def B1 : Formula := .not (.eq (succ x) .zero)
def B2 : Formula := .implies (.eq (succ x) (succ y)) (.eq x y)
def B3 : Formula := .eq (.add x .zero) x
def B4 : Formula := .eq (.add x (succ y)) (succ (.add x y))
def B5 : Formula := .eq (.mul x .zero) .zero
def B6 : Formula := .eq (.mul x (succ y)) (.add (.mul x y) x)
def B7 : Formula := .implies (.and (.le x y) (.le y x)) (.eq x y)
def B8 : Formula := .le x (.add x y)
def B9 : Formula := .le .zero x
def B10 : Formula := .or (.le x y) (.le y x)
def B11 : Formula := iffB (.le x y) (lt x (succ y))
def B12 : Formula := .implies (.not (.eq x .zero))
  (.someLE x (.eq (succ (.var 0)) (.var 1)))
def L1 : Formula := .implies (.bit x 0) (lt x (.length 0))
def L2 : Formula := .implies (.eq (succ x) (.length 0)) (.bit x 0)
def SE : Formula := .implies
  (.and (.eq (.length 0) (.length 1))
    (.allLE (.length 0) (.implies (lt (.var 0) (.length 0))
      (iffB (.bit (.var 0) 0) (.bit (.var 0) 1)))))
  (.strEq 0 1)

def basic : List Formula :=
  [B1,B2,B3,B4,B5,B6,B7,B8,B9,B10,B11,B12,L1,L2,SE]

/-- Old bounded formula p has free number variable zero for the bit index,
and an arbitrary finite tuple of other free parameters. The fresh output
string is bound at index zero; all old string references shift by one.
The bound is evaluated outside the bit-index number binder. -/
def comp (t : NTerm) (p : Formula) : FullFormula :=
  let bound := renameTerm id Nat.succ t
  .someS (.bounded (.and (.le (.length 0) bound)
    (.allLE bound (.implies
      (lt (.var 0) (renameTerm Nat.succ id bound))
      (iffB (.bit (.var 0) 0) (subBound NTerm.var Nat.succ p))))))

/-- All 15 basic formulas and bounded comprehension instances.
Allow term bounds as the capture-avoiding substitution instances of
the usual variable-bound schema; no arbitrary string quantifier in p. -/
inductive Axiom : FullFormula → Prop where
  | basicOf {p} : p ∈ basic → Axiom (.bounded p)
  | compOf (t : NTerm) (p : Formula) : Axiom (comp t p)

def Comprehension (M : Model) : Prop :=
  ∀ (p : Formula) (n : NEnv M) (s : SEnv M) (b : M.Num),
    ∃ z : M.Str, M.le (M.length z) b ∧
      ∀ j : M.Num, M.le j b ∧ j ≠ b →
        (M.bit j z ↔ Eval M (push j n) s p)

theorem eval_lt (M : Model) (n : NEnv M) (s : SEnv M) (a b : NTerm) :
    Eval M n s (lt a b) ↔
      M.le (evalTerm M n s a) (evalTerm M n s b) ∧
      evalTerm M n s a ≠ evalTerm M n s b := Iff.rfl

theorem eval_iffB (M : Model) (n : NEnv M) (s : SEnv M) (p q : Formula) :
    Eval M n s (iffB p q) ↔ (Eval M n s p ↔ Eval M n s q) :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.1,h.2⟩⟩

theorem comp_semantics (M : Model) (p : Formula) (t : NTerm)
    (n : NEnv M) (s : SEnv M) :
    Holds M n s (comp t p) ↔
      ∃ z : M.Str, M.le (M.length z) (evalTerm M n s t) ∧
        ∀ j : M.Num, M.le j (evalTerm M n s t) ∧ j ≠ evalTerm M n s t →
          (M.bit j z ↔ Eval M (push j n) s p) := by
  simp only [comp,Holds,Eval,lt,iffB,evalTerm,eval_renameTerm,eval_subBound,
    subSEnv,Function.comp_def,push]
  constructor
  · rintro ⟨z,hlen,h⟩
    refine ⟨z,hlen,?_⟩
    intro j hj
    exact ⟨(h j hj.1 hj).1,(h j hj.1 hj).2⟩
  · rintro ⟨z,hlen,h⟩
    refine ⟨z,hlen,?_⟩
    intro j _ hj
    exact ⟨(h j hj).1,(h j hj).2⟩

theorem satisfies_base (M : Model) (hb : ∀ p ∈ basic, UniversalTruth M p)
    (hc : Comprehension M) : Satisfies M Axiom := by
  intro p hp n s
  cases hp with
  | basicOf h => exact hb _ h n s
  | compOf t p => exact (comp_semantics M p t n s).2 (hc p n s (evalTerm M n s t))

/-- Literal V0 proof consequence uses the actual soundness theorem. -/
theorem base_nonproof (M : Model) (hb : ∀ p ∈ basic, UniversalTruth M p)
    (hc : Comprehension M) (p : FullFormula) (n : NEnv M) (s : SEnv M)
    (hfalse : ¬ Holds M n s p) : ¬ Provable Axiom p :=
  countermodel_nonproof M (satisfies_base M hb hc) n s hfalse

#print axioms eval_lt
#print axioms eval_iffB
#print axioms comp_semantics
#print axioms satisfies_base
#print axioms base_nonproof
end ATG.TwoSorted.V0
