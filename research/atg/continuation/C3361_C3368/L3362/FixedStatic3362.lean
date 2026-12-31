import StaticNative2981
import PrefixInduct3253
namespace ATG.PAResearch.L3362
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- General exact finite static transfer, not only the old q66 code.
def fixedWords3362(raw rank:List Bool)(i:Nat):List Bool:=if i=0 then raw++[true] else rank++[true]
def fixedNums3362(q b:Nat)(i:Nat):Nat:=if i=0 then q else b

include P in
theorem fixedStatic3362(raw rank:List Bool)(q b:Nat)
    (h:Eval listModel (fixedNums3362 q b) (fixedWords3362 raw rank) (staticFormula .decision)):
    Static3229 A P (num M q) (num M b) (embedWord2973 A (raw++[true])) (embedWord2973 A (rank++[true])):=by
  have he:= (evalFinite2981 A P (fun _=>True) (fixedWords3362 raw rank)
    (fun j=>embedWord2973 A (fixedWords3362 raw rank j)) (by
      intro j _
      by_cases hj:j=0
      · simp only [fixedWords3362,hj,if_true]
        simpa using embedMarkedLength2973 A P raw
      · simp only [fixedWords3362,hj,if_false]
        simpa using embedMarkedLength2973 A P rank)
    (fun _ _=>embedWordBit2973 A P _ _)
    (fixedNums3362 q b) _ (staticAllowed2981 .decision)).mpr h
  unfold Static3229
  have hn:(fun i=>num M (fixedNums3362 q b i))=(fun i=>if i=0 then num M q else num M b):=by
    funext i;unfold fixedNums3362;split <;> rfl
  have hs:(fun i=>embedWord2973 A (fixedWords3362 raw rank i))=
    (fun i=>if i=0 then embedWord2973 A (raw++[true]) else embedWord2973 A (rank++[true])):=by
    funext i;unfold fixedWords3362;split <;> rfl
  rw [hn,hs] at he
  exact he

include P in
theorem fixedTrace3362(raw rank:List Bool)(q b:Nat)(n T F:A.α)
    (h:Eval listModel (fixedNums3362 q b) (fixedWords3362 raw rank) (staticFormula .decision))
    (hF:(M).length F=A.succ n):
    ∃W,PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A (raw++[true])) W F:=by
  exact prefixTotal3253 A P (num M q) (num M b) n T _ _ F (fixedStatic3362 A P raw rank q b h) hF
#print axioms fixedStatic3362
#print axioms fixedTrace3362
end ATG.PAResearch.L3362
