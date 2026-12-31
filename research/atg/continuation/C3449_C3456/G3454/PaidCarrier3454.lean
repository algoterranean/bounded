import Budget3454
namespace G3446
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVLiteralGrammar
open ATG.BinaryPVBaseAxioms ATG.BinaryPVGrammarBits
open ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
open ATG.TwoSorted ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

/-- Concrete intrinsic carrier terms, with one spare high marker. -/
def sumCarrier {n:Nat}(a b:Term n):Term n:=mul (sh a one) (sh b one)
def prodCarrier {n:Nat}(a b:Term n):Term n:=sh a b

def envCarrier {n:Nat}(c:Term n):NTerm→Term n
 | .var _ | .length _=>c
 | .zero=>z
 | .one=>one
 | .add t u=>sumCarrier (envCarrier c t) (envCarrier c u)
 | .mul t u=>prodCarrier (envCarrier c t) (envCarrier c u)

def budgetCarrier : {n:Nat}→Formula→Term n→Term n
 | _,.not p,c=>budgetCarrier p c
 | _,.and p q,c | _,.or p q,c | _,.implies p q,c=>sumCarrier (budgetCarrier p c) (budgetCarrier q c)
 | _,.allLE t p,c | _,.someLE t p,c=>budgetCarrier p (sumCarrier c (envCarrier c t))
 | _,_,c=>c

/-- These are elementary length bounds for literal formed smash and
multiplication terms; no oracle or interpreter is postulated. -/
structure CarrierLaws {P:Structure}{M:Model}(B:Bridge P M):Prop where
  zero : ∀ {n:Nat}(x:Env P n),M.le M.zero (B.num (value P (z:Term n) x))
  one : ∀ {n:Nat}(x:Env P n),M.le M.one (B.num (value P (one:Term n) x))
  sum : ∀ {n:Nat}(x:Env P n)(u v:Term n),
    M.le (M.add (B.num (value P u x)) (B.num (value P v x))) (B.num (value P (sumCarrier u v) x))
  prod : ∀ {n:Nat}(x:Env P n)(u v:Term n),
    M.le (M.mul (B.num (value P u x)) (B.num (value P v x))) (B.num (value P (prodCarrier u v) x))

variable {P:Structure}{M:Model}(B:Bridge P M)(H:OrderFacts M)(K:CarrierLaws B)
include H K in
theorem termCarrier_dom {n:Nat}(x:Env P n)(c:Term n)(L:M.Num)
    (h:M.le L (B.num (value P c x)))(t:NTerm):
    M.le (envTerm M L t) (B.num (value P (envCarrier c t) x)):=by
  induction t with
  | var | length=>exact h
  | zero=>exact K.zero x
  | one=>exact K.one x
  | add t u ht hu=>exact H.trans _ _ _ (H.addMono _ _ _ _ ht hu) (K.sum x _ _)
  | mul t u ht hu=>exact H.trans _ _ _ (H.mulMono _ _ _ _ ht hu) (K.prod x _ _)

include H K in
theorem budgetCarrier_dom (p:Formula) :
    ∀ {n:Nat}(x:Env P n)(c:Term n)(L:M.Num),
      M.le L (B.num (value P c x))→
      M.le (Budget M p L) (B.num (value P (budgetCarrier p c) x)):=by
  induction p with
  | not p hp=>exact hp
  | and p q hp hq | or p q hp hq | implies p q hp hq=>
    intro n x c L h
    exact H.trans _ _ _ (H.addMono _ _ _ _ (hp x c L h) (hq x c L h)) (K.sum x _ _)
  | allLE t p hp | someLE t p hp=>
    intro n x c L h
    apply hp
    exact H.trans _ _ _ (H.addMono _ _ _ _ h (termCarrier_dom B H K x c L h t)) (K.sum x _ _)
  | falsum | truth | eq | le | bit | strEq=>intros;assumption

def literalSharp {n:Nat}(a b:Map n)(c:Term n)(p:Formula):BForm n:=
  normalize (fun i=>len (a i)) b (budgetCarrier p c) p

theorem literalSharp_syntax {n:Nat}(a b:Map n)(c:Term n)(p:Formula) :
    Sharp (literalSharp a b c p):=normalize_sharp p _ _ _

include H K in
theorem literalSharp_exact (down:∀a b,P.le a (B.mag b)→∃u,B.mag u=a)
    {n:Nat}(x:Env P n)(a b:Map n)(c:Term n)(p:Formula)
    (hn:∀i,M.le (nEnv B x a i) (B.num (value P c x)))
    (hs:∀i,M.le (M.length (sEnv B x b i)) (B.num (value P c x))):
    ATG.BinaryPVFOL.Holds P x (compileBound a b p)↔
    ATG.BinaryPVFOL.Holds P x (bEmbed (literalSharp a b c p)):=by
  let L:=B.num (value P c x)
  have h0:=budget_within M H p L (nEnv B x a) (sEnv B x b) hn hs
  have h1:=budgetCarrier_dom B H K p x c L (H.refl L)
  have h2:=within_mono M H p _ _ _ _ h1 h0
  have ha:∀i,value P (len (a i)) x=B.mag (nEnv B x a i):=fun i=>B.len_num _
  exact (bound_exact B p x a b).trans
    ((normalize_exact B down H.trans p x (fun i=>len (a i)) b (budgetCarrier p c)
      (nEnv B x a) ha h2).symm)

#print axioms termCarrier_dom
#print axioms budgetCarrier_dom
#print axioms literalSharp_syntax
#print axioms literalSharp_exact
end
end G3446
