import Totalization2597
namespace ATG.PAResearch.L2597
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2589
open Arithmetic (feval teval push)

-- An effective finite-query syntax with the actual L2581 Bad as a single
-- atomic deterministic query. No arbitrary first-order truth atom and no
-- unbounded universal/existential constructor.
inductive Paid : DFormula→Type
  | eq (s t:PATerm):Paid (.eq s t)
  | lt (s t:PATerm):Paid (dlt s t)
  | le (s t:PATerm):Paid (dle s t)
  | bad : Paid failureD
  | neg {f}:Paid f→Paid (.neg f)
  | imp {f g}:Paid f→Paid g→Paid (.imp f g)
  | and {f g}:Paid f→Paid g→Paid (dand f g)
  | or {f g}:Paid f→Paid g→Paid (dor f g)
  | subst (s:TS) {f}:Paid f→Paid (substF s f)
  | all (t:PATerm) {f}:Paid f→Paid (dallBelow t f)
  | ex (t:PATerm) {f}:Paid f→Paid (dexBelow t f)

-- This is a Boolean executable evaluator relative solely to the native Bad
-- query. Bounded binders perform an actual finite list scan.
def evalPaid (bad:Nat→Nat→Nat→Bool) {f:DFormula} (p:Paid f) (ρ:Nat→Nat):Bool :=
  match p with
  | .eq s t=>decide (s.evalE ρ=t.evalE ρ)
  | .lt s t=>decide (s.evalE ρ<t.evalE ρ)
  | .le s t=>decide (s.evalE ρ≤t.evalE ρ)
  | .bad=>bad (ρ 1) (ρ 2) (ρ 0)
  | .neg p=>!(evalPaid bad p ρ)
  | .imp p q=>!(evalPaid bad p ρ)||evalPaid bad q ρ
  | .and p q=>evalPaid bad p ρ&&evalPaid bad q ρ
  | .or p q=>evalPaid bad p ρ||evalPaid bad q ρ
  | .subst s p=>evalPaid bad p (fun i=>(s i).evalE ρ)
  | .all t p=>(List.range (t.evalE ρ)).all (fun i=>evalPaid bad p (pushE i ρ))
  | .ex t p=>(List.range (t.evalE ρ)).any (fun i=>evalPaid bad p (pushE i ρ))

-- Exact historic leastWindowD is already in this paid class.
def paidRowWindow : Paid rowWindowD :=
  .all (.var 2) (.imp (.le (.succ .zero) (.var 0)) (.ex (.var 1)
    (.subst _ .bad)))

def paidWindow : Paid windowD := .all _ (.subst _ paidRowWindow)

def paidWindowPrefix : Paid windowPrefixD := .all _ (.neg (.subst _ paidWindow))

def paidLeastWindow : Paid leastWindowD := .and paidWindow paidWindowPrefix

-- Search targets are finite-test relations, whose unique satisfying output
-- is found by sequential unbounded search if total. Arbitrary first-order
-- definability is not allowed as a certificate that a graph is paid.
def PaidEscape : Prop :=
  ∀(f:DFormula),Nonempty (Paid f)→ModelTotal f→∃K B e d:Nat,
    feval StandardNat (windowEnv StandardNat B K) f∧e<K∧d<K∧1≤d∧
      ∀z:Nat,z<B→¬NumericBad StandardNat StandardNat_PA e d z

theorem positive_of_paid_escape (h:PaidEscape):PositivePA := by
  classical
  by_contra hn
  have ht:ModelTotal leastWindowD:=(no_positive_iff_model_total).mp hn
  obtain ⟨K,B,e,d,hg,he,hd,hpos,hs⟩:=h leastWindowD ⟨paidLeastWindow⟩ ht
  exact ((standard_not_covers_iff K B).mpr ⟨e,d,he,hd,hpos,hs⟩)
     ((leastWindow_eval StandardNat StandardNat_PA B K).mp hg).1

theorem pair_of_PneNP_paid_escape (hneg:¬PNP.Complexity.PeqNP) (h:PaidEscape):
    (∃M:Arithmetic.{0},ModelsPA M∧∃ρ:M.Env,feval M ρ PA_TDec)∧
    (∃N:Arithmetic.{0},ModelsPA N∧∃ρ:N.Env,¬feval N ρ PA_TDec) := by
  exact ⟨positive_of_paid_escape h,⟨StandardNat,StandardNat_PA,(fun _=>(0:Nat)),
    fun hp=>hneg ((standard_named_PeqNP (fun _=>(0:Nat))).mp hp)⟩⟩

#print axioms paidLeastWindow
#print axioms positive_of_paid_escape
#print axioms pair_of_PneNP_paid_escape
end ATG.PAResearch.L2597
