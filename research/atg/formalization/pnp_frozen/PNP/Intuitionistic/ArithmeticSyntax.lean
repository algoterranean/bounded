import PNP.Intuitionistic.FeasibleTerms

/-! First-order Buss arithmetic syntax with primitive conjunction/disjunction.
Variables have numeric names. Quantifiers bind names by environment update;
there are no higher-order formula constructors or semantic-predicate atoms.
Bounded quantifiers below expand into the ordinary quantifiers/connectives.
-/
namespace PNP.Intuitionistic

inductive ATerm where
  | var : Nat → ATerm
  | num : Nat → ATerm
  | add : ATerm → ATerm → ATerm
  | mul : ATerm → ATerm → ATerm
  | half : ATerm → ATerm
  | len : ATerm → ATerm
  | smash : ATerm → ATerm → ATerm
  deriving DecidableEq, Repr

instance (n : Nat) : OfNat ATerm n := ⟨.num n⟩
instance : Add ATerm := ⟨.add⟩
instance : Mul ATerm := ⟨.mul⟩

abbrev NEnv := Nat → Nat

def NEnv.set (ρ : NEnv) (v value : Nat) : NEnv :=
  fun i => if i = v then value else ρ i

@[simp] theorem NEnv.set_same (ρ : NEnv) (v n : Nat) : ρ.set v n v = n := by
  simp [set]

def ATerm.eval (ρ : NEnv) : ATerm → Nat
  | .var v => ρ v
  | .num n => n
  | .add s t => eval ρ s + eval ρ t
  | .mul s t => eval ρ s * eval ρ t
  | .half t => eval ρ t / 2
  | .len t => bitLength (eval ρ t)
  | .smash s t => 2 ^ (bitLength (eval ρ s) * bitLength (eval ρ t))

def ATerm.vars : ATerm → List Nat
  | .var v => [v]
  | .num _ => []
  | .add s t | .mul s t | .smash s t => s.vars ++ t.vars
  | .half t | .len t => t.vars

def ATerm.program {Γ : List Ty} (σ : Nat → Term Γ .nat) : ATerm → Term Γ .nat
  | .var v => σ v
  | .num n => .num n
  | .add s t => .app (.app (.prim .add) (s.program σ)) (t.program σ)
  | .mul s t => .app (.app (.prim .mul) (s.program σ)) (t.program σ)
  | .half t => .app (.prim .half) (t.program σ)
  | .len t => .app (.prim .len) (t.program σ)
  | .smash s t => .app (.app (.prim .smash) (s.program σ)) (t.program σ)

theorem ATerm.eval_program (t : ATerm) (σ : Nat → Term Γ .nat) (ρ : Env Γ) :
    (t.program σ).eval ρ = t.eval (fun i => (σ i).eval ρ) := by
  induction t <;> simp_all [program, Term.eval, Prim.eval, eval]

inductive Formula where
  | eq : ATerm → ATerm → Formula
  | le : ATerm → ATerm → Formula
  | conj : Formula → Formula → Formula
  | disj : Formula → Formula → Formula
  | imp : Formula → Formula → Formula
  | all : Nat → Formula → Formula
  | ex : Nat → Formula → Formula
  deriving DecidableEq, Repr

namespace Formula

def bot : Formula := .eq (.num 0) (.num 1)
def top : Formula := .eq (.num 0) (.num 0)
def neg (A : Formula) : Formula := .imp A bot
def iff (A B : Formula) : Formula := .conj (.imp A B) (.imp B A)
def lt (s t : ATerm) : Formula := .le (.add s (.num 1)) t
def bAll (v : Nat) (t : ATerm) (A : Formula) : Formula :=
  .all v (.imp (.le (.var v) t) A)
def bEx (v : Nat) (t : ATerm) (A : Formula) : Formula :=
  .ex v (.conj (.le (.var v) t) A)

def truth (ρ : NEnv) : Formula → Prop
  | .eq s t => s.eval ρ = t.eval ρ
  | .le s t => s.eval ρ ≤ t.eval ρ
  | .conj A B => truth ρ A ∧ truth ρ B
  | .disj A B => truth ρ A ∨ truth ρ B
  | .imp A B => truth ρ A → truth ρ B
  | .all v A => ∀ n, truth (ρ.set v n) A
  | .ex v A => ∃ n, truth (ρ.set v n) A

def freeVars : Formula → List Nat
  | .eq s t | .le s t => s.vars ++ t.vars
  | .conj A B | .disj A B | .imp A B => A.freeVars ++ B.freeVars
  | .all v A | .ex v A => A.freeVars.filter (· != v)

/-- Recognizes genuinely bounded quantifiers, including bound-variable freshness. -/
def isBounded : Formula → Bool
  | .eq _ _ | .le _ _ => true
  | .conj A B | .disj A B | .imp A B => A.isBounded && B.isBounded
  | .all v (.imp (.le (.var w) t) A) =>
      (v == w) && !(t.vars.contains v) && A.isBounded
  | .ex v (.conj (.le (.var w) t) A) =>
      (v == w) && !(t.vars.contains v) && A.isBounded
  | .all _ _ | .ex _ _ => false

def size : Formula → Nat
  | .eq _ _ | .le _ _ => 1
  | .conj A B | .disj A B | .imp A B => 1 + A.size + B.size
  | .all _ A | .ex _ A => 1 + A.size

/-- Unit/product presentation of realizer tuples. Negation retains an
inessential function into Unit; it has a closed constant realizer exactly
when its antecedent has no realizer. -/
@[reducible] def rty : Formula → Ty
  | .eq _ _ | .le _ _ => .unit
  | .conj A B => .prod A.rty B.rty
  | .disj A B => .prod .nat (.prod A.rty B.rty)
  | .imp A B => .arr A.rty B.rty
  | .all _ A => .arr .nat A.rty
  | .ex _ A => .prod .nat A.rty

end Formula
end PNP.Intuitionistic
