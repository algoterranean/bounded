import SearchReadKeep3411
namespace ATG.PAResearch.Z3411
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def SearchInitI(q b n T W:A.α):Prop:=
  (M).bit (sStateAt M q b n T A.zero A.zero) W∧
  (M).bit (sInputAt M q b n T A.zero A.zero) W∧
  (∀j,leP A j (num M 2)→ltI M j (num M 2)→
    (M).bit (sHeadAt M q b n T A.zero j A.zero) W∧
    ∀p,leP A p T→pairAtI M W (sCellAt M q b n T A.zero j p) A.zero)∧
  (M).bit (sOutLen M q b n T A.zero A.zero) W

include P in
theorem searchInitExact3411(q b n T e W F:A.α):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynInitial .search 0)↔
    SearchInitI A P q b n T W:=by
  simp [SearchInitI,dynInitial,Eval,evalTerm,stepEnvI,stringsI,free,eq,le,bit,
      PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.not,add,mul,zero,one,succ,
      numeral,evalNumeral,push,dynState,dynIn,dynHead,dynCell,dynOutLen,dynBase,
      dynRowSize,dynRankSize,dynOutBase,dynCellBase,dynHeadBase,dynT,dynB,dynN,dynQ,dynK,tapes,fields,
      sc,sHeadBase,sCellBase,sOutBase,sRowSize,sRowBase,sOutLen,sStateAt,sInputAt,sHeadAt,sCellAt,
      existsN,all,imp,lt,twoBitValue,pairAtI,ltI,and_imp]
  constructor
  · rintro ⟨h0,h1,h2,h3⟩
    refine ⟨h0,h1,?_,h3⟩
    intro j hj hj' hne
    obtain ⟨hh,hc⟩:=h2 j hj' hne
    refine ⟨hh,?_⟩
    intro p hp
    rcases hc p hp with h|h|h
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · rintro ⟨h0,h1,h2,h3⟩
    refine ⟨h0,h1,?_,h3⟩
    intro j hj hne
    obtain ⟨hh,hc⟩:=h2 j hj hj hne
    refine ⟨hh,?_⟩
    intro p hp
    rcases hc p hp with h|h|h
    · exact Or.inl h.2
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

include P in
theorem searchInitKeep3411(q b n T target W V e F:A.α)
    (K:SearchKeep3404 A P q b n T target W V)(hne:A.zero≠target)
    (h:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynInitial .search 0)):
    Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e V F) (dynInitial .search 0):=by
  have hz:leP A A.zero T:=zero_le A C _
  have hq:leP A A.zero (sc M q):=zero_le A C _
  have hn:leP A A.zero (sc M n):=zero_le A C _
  have S:=searchKeepRow3411 A P q b n T target W V A.zero K hz hne
  have hh:SearchInitI A P q b n T W:=(searchInitExact3411 A P q b n T e W F).mp h
  apply (searchInitExact3411 A P q b n T e V F).mpr
  refine ⟨(S.state A.zero hq).mpr hh.1,(S.input A.zero hn).mpr hh.2.1,?_,(S.len A.zero hz).mpr hh.2.2.2⟩
  intro j hj hj'
  have hJ:ltP A j (num M 2):=(strictPA3085 A P _ _).mp hj'
  obtain ⟨hhead,hcell⟩:=hh.2.2.1 j hj hj'
  refine ⟨(S.head j A.zero hJ hz).mpr hhead,?_⟩
  intro p hp
  obtain ⟨h0,h1⟩:=S.cell j p hJ hp
  exact (pairTransport3245 A P V W _ _ A.zero h0 h1).mpr (hcell p hp)

#print axioms searchInitExact3411
#print axioms searchInitKeep3411
end ATG.PAResearch.Z3411
