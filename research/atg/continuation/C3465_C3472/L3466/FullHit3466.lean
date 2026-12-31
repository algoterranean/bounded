import Hit3466
namespace ATG.PAResearch.L3466
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3370 ATG.PAResearch.L3458
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
open Arithmetic (feval beta teval)
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

include P in
theorem closeUnique3466(F m start L j endp:A.α)
 (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L))
 (hEnd:sc M endp=L)
 (hJ:RawWindowCode M (GlobalRawCode M F m) start L j (nv M 1)):j=endp:=by
 obtain ⟨e,he,hOpen,hClose,hCov⟩:=hGrammar.2
 have hE:e=endp:=by
   have hh:sc M e=sc M endp:=he.trans hEnd.symm
   rw [scEq3005 A P e,scEq3005 A P endp] at hh
   exact (C).inj _ _ hh
 subst e
 let Q:=RawWindowCode M (GlobalRawCode M F m) start L
 have bad(c:Nat)(hc:c≠1)(h:Q j (nv M c)):False:=by
   have he:=hGrammar.1.2.2 _ _ _ h hJ
   rw [numNV3085 A P,numNV3085 A P] at he
   exact hc (numInj2981 A P he)
 rcases hCov j (nv M 1) hJ with h|h|⟨i,a,p,hl,_,hlo,hhi,_⟩
 · have z:nv M 1=(M).zero:=h.2
   rw [numNV3085 A P] at z
   have hn:1=0:=numInj2981 A P z
   omega
 · exact h.1
 · have hhi':leP A j (literalEnd3093 A i a):=by
     unfold literalEnd3093
     rw [numNV3085 A P,numSucc2973 A P 1,numSucc2973 A P 0,show N 0=A.zero from rfl] at hhi
     change leP A j (A.add i (A.add a (A.succ (A.succ A.zero)))) at hhi
     simpa only [(C).addS,(C).add0] using hhi
   rcases literalOccupied3093 A P Q i a p j hl hlo hhi' with h|h|h|h
   · exact False.elim (bad 2 (by decide) h)
   · exact False.elim (bad 3 (by decide) h)
   · exact False.elim (bad 4 (by decide) h)
   · exact False.elim (bad 5 (by decide) h)

include P in
theorem rosterRawHit3466(g:GrammarRoster3458 A)(w F m start L width:A.α)
 (hg:GrammarRosterGood3458 A P g F m start L width)
 (hGrammar:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F m) start L)):
 RawHitI M (RawWindowCode M (GlobalRawCode M F m) start L) (fun i=>(M).bit i w)↔RosterHit3466 A P g w g.count:=by
 let Q:=RawWindowCode M (GlobalRawCode M F m) start L
 obtain ⟨endp,hEnd,_,hClose,_⟩:=hGrammar.2
 have hc:=closeUnique3466 A P F m start L _ endp hGrammar hEnd hg.close
 rw [←rosterPrefixHit3466 A P g w F m start L width g.count hg hGrammar (le_refl A C _),hc]
 change (∃i a p,RawLiteralI M Q i a p∧((M).bit a w↔p=(M).one))↔_
 have hClose':Q endp (nv M 1):=by rw [numNV3085 A P,←oneNum3370 A P];exact hClose
 constructor
 · rintro ⟨i,a,p,hl,hv⟩
   have hb:=literalEndBound3466 A P F m start L endp i a p hGrammar hEnd hClose' hl
   exact ⟨i,a,p,le_lt_trans A C _ _ _ (add_ge_left A _ _) hb,hl,hv⟩
 · rintro ⟨i,a,p,_,hl,hv⟩;exact ⟨i,a,p,hl,hv⟩

#print axioms closeUnique3466
#print axioms rosterRawHit3466
end ATG.PAResearch.L3466
