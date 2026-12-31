import UnsafeClause3490
import LiteralCoverage3474
namespace ATG.PAResearch.L3490
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3370 ATG.PAResearch.L3458 ATG.PAResearch.L3466 ATG.PAResearch.L3474 ATG.PAResearch.L3482
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem nameBoundTokenLength3490(F m t L i a p:A.α)
 (h:RawLiteralI M (RawWindowCode M (GlobalRawCode M F m) t L) i a p):
 ltP A a L:=by
 have he:=rawLiteralEnd3093 A P _ i a p h
 have hlt:ltP A (literalEnd3093 A i a) L:=(strictPA3085 A P _ _).mp he.1
 have hle:leP A a (literalEnd3093 A i a):=le_trans A C _ _ _
   (lt_le A _ _ (lt_trans A C _ _ _ (lt_self_succ A C a) (lt_self_succ A C _)))
   (add_ge_right A C _ _)
 exact le_lt_trans A C _ _ _ hle hlt

def wideEnv3490(A:Arithmetic.{0})(g:GrammarRoster3458 A)(width:A.α):A.Env:=
 fun i=>if i=0 then g.nameA else if i=1 then g.nameB else width
-- [k,nameA,nameB,width], bind name.
def wideD3490:DFormula:=.ex (dand (dbeta (.var 2) (.var 3) (.var 1) (.var 0)) (dle (.var 4) (.var 0)))
theorem wideExact3490(g:GrammarRoster3458 A)(width k:A.α):
 feval E (Arithmetic.push k (wideEnv3490 A g width)) wideD3490↔leP A width (name3458 A P g k):=by
 unfold wideD3490
 change (∃a,feval E (Arithmetic.push a (Arithmetic.push k (wideEnv3490 A g width))) (dand _ _))↔_
 simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dle_eval E H]
 change (∃a,a=name3458 A P g k∧leP A width a)↔_
 constructor
 · rintro ⟨a,rfl,h⟩;exact h
 · intro h;exact ⟨_,rfl,h⟩

-- Obtain both grammar roster and least offending literal, without a
-- supplied width-valid roster or an externally least nonstandard index.
include P in
theorem firstWide3490(F m t L width:A.α)
 (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) t L))
 (hWide:HugeLiteral3490 A P F m t L width):
 ∃g:GrammarRoster3458 A,GrammarRosterGood3458 A P g F m t L L∧
 ∃K,ltP A K g.count∧leP A width (name3458 A P g K)∧
 ∀k,ltP A k K→ltP A (name3458 A P g k) width:=by
 obtain ⟨g,hg⟩:=rosterExists3466 A P F m t L L hGrammar (fun i a p h=>nameBoundTokenLength3490 A P F m t L i a p h)
 obtain ⟨i,a,p,hl,ha⟩:=hWide
 obtain ⟨j,hj,_,ha',_⟩:=literalCovered3474 A P g F m t L L i a p hg hGrammar hl
 have hBad:leP A width (name3458 A P g j):=ha' ▸ ha
 obtain ⟨K,hK,hBad',hBefore⟩:=leastFormula3490 A P wideD3490 (wideEnv3490 A g width) j ((wideExact3490 A P g width j).mpr hBad)
 refine ⟨g,hg,K,le_lt_trans A C _ _ _ hK hj,(wideExact3490 A P g width K).mp hBad',?_⟩
 intro k hk
 by_contra hn
 exact hBefore k hk ((wideExact3490 A P g width k).mpr (not_lt_le A C _ _ hn))
#print axioms nameBoundTokenLength3490
#print axioms wideExact3490
#print axioms firstWide3490
end ATG.PAResearch.L3490
