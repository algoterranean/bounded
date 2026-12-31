import TypedQ3213
namespace ATG.PAResearch.L3213
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781
open ATG.PAResearch.L3205
open ATG.TwoSorted PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier PaperI.NativeSATCode
open Arithmetic (feval push)
set_option maxHeartbeats 1000000
attribute [local irreducible] physicalFieldsD3213 unaryD3213
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "B" => expanded_beta A C
local notation "I" => expanded_induction A C
local notation "L" => expanded_length_laws A C
local notation "codeW" => embedWord2973 A nativeWord

-- Free [w,u,d,F,e]. Eight typed existential fields are the historical Q tuple.
def qEnv3213(w u d F e:A.α):A.Env
  | 0=>w | 1=>u | 2=>d | 3=>F | _=>e
def qUnaryMap3213:TS:=fun i=>if i=0 then .var 1 else .var 2
def qBody3213:DFormula:=
  .ex (.ex (.ex (.ex (.ex (.ex (.ex (.ex
    (dor (physicalFieldsD3213 true) (physicalFieldsD3213 false)))))))))
def typedQD3213:DFormula:=
  dand (substF qUnaryMap3213 unaryD3213)
    (dand (dle (.succ .zero) (.var 2)) qBody3213)
include P in
theorem typedQExact3213(e F d u w:A.α):
    feval E (qEnv3213 A w u d F e) typedQD3213↔PhysicalQ2941 A P e F d u w:=by
  unfold typedQD3213 PhysicalQ2941
  -- Keep the actual checker formulas opaque to unification.

  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.substF_eval,Arithmetic.dle_eval E H]
  have hu:Arithmetic.envT E (qEnv3213 A w u d F e) qUnaryMap3213=
      Arithmetic.push u (fun _=>d):=by funext i;cases i<;>rfl
  rw [hu]
  apply and_congr (unaryExact3213 A P u d)
  apply and_congr Iff.rfl
  have hq:feval E (qEnv3213 A w u d F e) qBody3213↔
      (∃t q b n trace clock timeUnary assn,
        Fields3213 A P true t q b n trace clock timeUnary assn w d F e∨
        Fields3213 A P false t q b n trace clock timeUnary assn w d F e):=by
    unfold qBody3213
    change (∃t q b n trace clock U a,
      feval E (Arithmetic.push a (Arithmetic.push U (Arithmetic.push clock
        (Arithmetic.push trace (Arithmetic.push n (Arithmetic.push b (Arithmetic.push q
        (Arithmetic.push t (qEnv3213 A w u d F e)))))))))
        (dor (physicalFieldsD3213 true) (physicalFieldsD3213 false)))↔_
    apply exists_congr;intro t
    apply exists_congr;intro q
    apply exists_congr;intro b
    apply exists_congr;intro n
    apply exists_congr;intro trace
    apply exists_congr;intro clock
    apply exists_congr;intro U
    apply exists_congr;intro a
    have he:Arithmetic.push a (Arithmetic.push U (Arithmetic.push clock
        (Arithmetic.push trace (Arithmetic.push n (Arithmetic.push b (Arithmetic.push q
        (Arithmetic.push t (qEnv3213 A w u d F e))))))))=
      fieldsEnv3213 A t q b n trace clock U a w u d F e:=by
      funext i
      rcases i with _|_|_|_|_|_|_|_|_|_|_|_|i<;>rfl
    rw [he,Arithmetic.dor_eval]
    exact or_congr (fieldsExact3213 A P true t q b n trace clock U a w u d F e)
      (fieldsExact3213 A P false t q b n trace clock U a w u d F e)
  apply hq.trans
  constructor
  · rintro ⟨t,q,b,n,trace,clock,U,a,h|h⟩
    · exact ⟨true,t,q,b,n,trace,clock,U,a,h.1,h.2.1,h.2.2.1,h.2.2.2.1,
        Or.inl ⟨rfl,h.2.2.2.2⟩⟩
    · exact ⟨false,t,q,b,n,trace,clock,U,a,h.1,h.2.1,h.2.2.1,h.2.2.2.1,
        Or.inr ⟨rfl,h.2.2.2.2.1,h.2.2.2.2.2⟩⟩
  · rintro ⟨v,t,q,b,n,trace,clock,U,a,ht,hU,hrec,hclock,h|h⟩
    · exact ⟨t,q,b,n,trace,clock,U,a,Or.inl ⟨ht,hU,h.1 ▸ hrec,hclock,h.2⟩⟩
    · exact ⟨t,q,b,n,trace,clock,U,a,Or.inr ⟨ht,hU,h.1 ▸ hrec,hclock,h.2⟩⟩

#print axioms typedQExact3213
end ATG.PAResearch.L3213
