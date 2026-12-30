import FullPAKernel2669
namespace ATG.PAResearch.L2701
-- This deliberately studies only the candidate's abstract propositional
-- rule package. It does NOT claim an alternative model of PA with
-- quantified equality and induction.
inductive PropSyntax
  | atom : Nat→PropSyntax
  | imp : PropSyntax→PropSyntax→PropSyntax
  | neg : PropSyntax→PropSyntax

inductive PropProof : PropSyntax→Type where
  | ident (f):PropProof (.imp f f)
  | k (f g):PropProof (.imp f (.imp g f))
  | s (f g h):PropProof (.imp (.imp f (.imp g h)) (.imp (.imp f g) (.imp f h)))
  | dn (f):PropProof (.imp (.neg (.neg f)) f)
  | dn_intro (f):PropProof (.imp f (.neg (.neg f)))
  | contra (f g):PropProof (.imp f g)→PropProof (.imp (.neg g) (.neg f))
  | mp {f g}:PropProof (.imp f g)→PropProof f→PropProof g

abbrev TV:=Bool×Bool
def top:TV:=(true,true)
def impl (x y:TV):TV:=(!x.1||y.1,!x.2||y.2)
def nswap (x:TV):TV:=(!x.2,!x.1)
def evalP (ρ:Nat→TV):PropSyntax→TV
  | .atom n=>ρ n
  | .imp a b=>impl (evalP ρ a) (evalP ρ b)
  | .neg a=>nswap (evalP ρ a)

theorem k_valid (a b:TV):impl a (impl b a)=top:=by
  obtain ⟨a0,a1⟩:=a;obtain ⟨b0,b1⟩:=b
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> decide

theorem s_valid (a b c:TV):
    impl (impl a (impl b c)) (impl (impl a b) (impl a c))=top:=by
  obtain ⟨a0,a1⟩:=a;obtain ⟨b0,b1⟩:=b;obtain ⟨c0,c1⟩:=c
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> cases c0 <;> cases c1 <;> decide

theorem ident_valid (a:TV):impl a a=top:=by
  obtain ⟨a,b⟩:=a;cases a <;> cases b <;> decide
theorem involutive (a:TV):nswap (nswap a)=a:=by
  obtain ⟨a,b⟩:=a;cases a <;> cases b <;> decide
theorem contra_valid (a b:TV) (h:impl a b=top):impl (nswap b) (nswap a)=top:=by
  obtain ⟨a0,a1⟩:=a;obtain ⟨b0,b1⟩:=b
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp [impl,top,nswap] at *
theorem mp_valid (a b:TV) (ha:a=top) (hab:impl a b=top):b=top:=by
  subst a
  obtain ⟨b0,b1⟩:=b
  cases b0 <;> cases b1 <;> simp [impl,top] at *

theorem propProof_sound (ρ:Nat→TV):∀{f},PropProof f→evalP ρ f=top
  | _,.ident _=>ident_valid _
  | _,.k _ _=>k_valid _ _
  | _,.s _ _ _=>s_valid _ _ _
  | _,.dn f=>by change impl (nswap (nswap (evalP ρ f))) (evalP ρ f)=top;rw [involutive];exact ident_valid _
  | _,.dn_intro f=>by change impl (evalP ρ f) (nswap (nswap (evalP ρ f)))=top;rw [involutive];exact ident_valid _
  | _,.contra _ _ p=>contra_valid _ _ (propProof_sound ρ p)
  | _,.mp p q=>mp_valid _ _ (propProof_sound ρ q) (propProof_sound ρ p)

-- Familiar Hilbert axiom schema of contraposition as a FORMULA,
-- not the global inference rule.
def classicalC (f g:PropSyntax):PropSyntax:=
  .imp (.imp (.neg g) (.neg f)) (.imp f g)

def separatingEnv (n:Nat):TV:=if n=0 then (true,false) else (false,true)

theorem C_countermodel:evalP separatingEnv (classicalC (.atom 0) (.atom 1))≠top:=by decide
theorem propositional_C_not_derived:¬Nonempty (PropProof (classicalC (.atom 0) (.atom 1))):=by
  rintro ⟨p⟩
  exact C_countermodel (propProof_sound separatingEnv p)

-- The missing axiom is sound in genuine PA, should be added if a
-- cited standard Hilbert calculus needs it. It is not an independence
-- statement about arithmetic, only a precise calculus-audit result.
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval)
def literalClassicalC (f g:DFormula):DFormula:=
  .imp (.imp (.neg g) (.neg f)) (.imp f g)
theorem literalClassicalC_valid (A:Arithmetic) (ρ:A.Env) (f g:DFormula):
    feval A ρ (literalClassicalC f g):=by
  intro h hf
  exact Classical.byContradiction (fun ng=>h ng hf)

#print axioms propProof_sound
#print axioms propositional_C_not_derived
#print axioms literalClassicalC_valid
end ATG.PAResearch.L2701
