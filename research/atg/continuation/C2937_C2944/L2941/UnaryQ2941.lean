import GuardedWindow2933
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.TwoSorted
open PaperI.OrdinaryVerifier PaperI.ActualDecisionSyntax
open Arithmetic (feval)
set_option maxHeartbeats 2000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

-- Physical marked unary: raw d ones, followed by the marker 1.
-- Includes actual internal d, not an exterior standard numeral.
def MarkedUnary2941(d u:A.α):Prop:=
  (M).length u=A.succ d∧
  (∀j,ltP A j d→(M).bit j u)∧(M).bit d u

include P in
theorem markedUnaryExists2941(d:A.α):∃u,MarkedUnary2941 A P d u:=by
  obtain ⟨u,hlen,hbit,hmark⟩:=actual_marked_comprehension A P (.eq .zero .zero) d (fun _=>A.zero)
  exact ⟨u,hlen,fun j hj=>(hbit j hj).mpr rfl,hmark⟩

-- Literal physical Q fields from packed_q.py: typed tuple, not a
-- fabricated encompassing serialization. The terminal clock itself
-- is the actual old one-hot capped rectangular word.
def PhysicalQ2941(e F d u challenge:A.α):Prop:=
    MarkedUnary2941 A P d u ∧leP A (oneA A) d∧
    ∃v:Bool,∃t q b n trace clock timeUnary assignment:A.α,
      leP A (oneA A) t∧MarkedUnary2941 A P t timeUnary ∧
      Eval M (terminalNums M q b n t) (terminalStrings M e F trace)
        (PaperI.TerminalFormula.firstRecord v)∧
      Eval M (clockNums M n t d) (fun _=>clock) PaperI.NativeFormula.clockFormula ∧
      ((v=true∧Check A P rawCheckD (rawEnv A F assignment))∨
       (v=false∧assignment=oneA A∧¬Check A P rawCheckD (rawEnv A F challenge)))

include P in
theorem physicalQFields2941(e F d u w:A.α)
    (hu:MarkedUnary2941 A P d u)(hd:leP A (oneA A) d)
    (h:SignedPhysical2933 A P e F d w):PhysicalQ2941 A P e F d u w:=by
  refine ⟨hu,hd,?_⟩
  rcases h with ⟨ht,a,ha⟩|⟨ht,hn⟩
  · obtain ⟨t,q,b,n,Z,W,hrec,hclock⟩:=ht
    obtain ⟨U,hU⟩:=markedUnaryExists2941 A P t
    exact ⟨true,t,q,b,n,Z,W,U,a,actual_record_pos A P true e F t q b n Z hrec,
      hU,hrec,hclock,Or.inl ⟨rfl,ha⟩⟩
  · obtain ⟨t,q,b,n,Z,W,hrec,hclock⟩:=ht
    obtain ⟨U,hU⟩:=markedUnaryExists2941 A P t
    exact ⟨false,t,q,b,n,Z,W,U,oneA A,actual_record_pos A P false e F t q b n Z hrec,
      hU,hrec,hclock,Or.inr ⟨rfl,rfl,hn⟩⟩

include P in
theorem physicalQWindow2941(e:A.α)
    (h:∀z,legal2933 A P z→
      (UnclockedTerminal2933 A P true e z∧NumericSat A P z)∨
      (UnclockedTerminal2933 A P false e z∧¬NumericSat A P z)):
    ∀N,∃D U,MarkedUnary2941 A P D U∧leP A (oneA A) D∧
      ∀z,leP A ((M).length z) N→legal2933 A P z→
        ∀w,PhysicalQ2941 A P e z D U w:=by
  intro N
  obtain ⟨D,hd,hD⟩:=guardedFiniteWindow2933 A P e h N
  obtain ⟨U,hU⟩:=markedUnaryExists2941 A P D
  exact ⟨D,U,hU,hd,fun z hz hl w=>physicalQFields2941 A P e z D U w hU hd (hD z hz hl w)⟩

#print axioms markedUnaryExists2941
#print axioms physicalQFields2941
#print axioms physicalQWindow2941
end ATG.PAResearch.L2781
