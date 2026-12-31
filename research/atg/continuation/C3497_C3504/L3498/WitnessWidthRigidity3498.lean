import ValWidth3498
namespace ATG.PAResearch.L3498
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3321 ATG.PAResearch.L3205 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3490 ATG.PAResearch.L3474
open ATG.PAResearch.NativeDynamic2957 ATG.TwoSorted PaperI.Native PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.OrdinaryVerifier ATGPaperIIIV0Arith
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

-- Original nonempty verifier branch cannot validate a width-zero word
-- or an empty raw input; its maximum literal witness forces positive m.
include P in
theorem verifierNonempty3498(F w m:A.α)(h:GlobalRawVerifier M F w m):
 (M).length F≠(M).one∧(M).length w≠(M).one:=by
 obtain ⟨hf,_,_,cap,hw,_,_,hMax,_⟩:=h
 have hw':(M).length w=A.succ (A.succ cap):=by rw [actual_suc A P,actual_suc A P] at hw;exact hw
 have oneEq:(M).one=A.succ A.zero:=(oneNum3370 A P).trans (numSucc2973 A P 0)
 refine ⟨?_,?_⟩
 · intro hF
   obtain ⟨t,L,j,p,hg,_⟩:=hMax
   have ha:=gramClauseBound3474 A P F m t L hg
   have hm:ltP A A.zero m:=lt_le_trans A C _ _ _ ha.1 (le_trans A C _ _ _ (add_ge_right A C _ _) ha.2.1)
   have hm3:ltP A A.zero (A.mul (N 3) m):=positive_mul A C _ _ (numLt3362 A P 0 3 (by decide)) hm
   rw [actual_suc A P,numNV3085 A P,hF,oneEq] at hf
   exact ((strictPA3085 A P _ _).mpr hm3).2 ((C).inj _ _ hf)
 · intro hW
   rw [hW,oneEq] at hw'
   exact (C).noZero _ ((C).inj _ _ hw').symm

include P in
theorem globalWitnessSameWidth3498(F x y m:A.α)
 (hx:GlobalRawVerifier M F x m)(hy:GlobalRawVerifier M F y m):
 (M).length x=(M).length y:=by
 obtain ⟨_,_,_,a,hLenX,_,hUpX,hMaxX,_⟩:=hx
 obtain ⟨_,_,_,b,hLenY,_,hUpY,hMaxY,_⟩:=hy
 obtain ⟨t,L,i,p,hg,hl⟩:=hMaxX
 obtain ⟨t',L',i',p',hg',hl'⟩:=hMaxY
 have hab:leP A a b:=hUpY t L hg i a p hl
 have hba:leP A b a:=hUpX t' L' hg' i' b p' hl'
 have he:a=b:=le_antisymm A C _ _ hab hba
 rw [he] at hLenX;exact hLenX.trans hLenY.symm

-- Every successful historical marked witness has the SAME internal
-- width. The least-width order is therefore an actual invariant of
-- accepted legacy formulas, not merely a tie-breaking convention.
include P in
theorem allWitnessesSameWidth3498(F x y:A.α)
 (hx:Check A P rawCheckD (rawEnv A F x))
 (hy:Check A P rawCheckD (rawEnv A F y)):
 (M).length x=(M).length y:=by
 have hvx:Eval M (fun _=>A.zero) (rawInputs M F x) ordinaryRawVerifierFormula:=(rawCheck_exact A P F x).mp hx
 have hvy:Eval M (fun _=>A.zero) (rawInputs M F y) ordinaryRawVerifierFormula:=(rawCheck_exact A P F y).mp hy
 rcases hvx with hx'|hx'
 · obtain ⟨m,hxm⟩:=(actualRawVerifierFormula_semI (basic_facts M (literalPAV03205 A P) (rawInputs M F x)) (literalPAV03205 A P) (rawInputs M F x) _).mp hx'
   rcases hvy with hy'|hy'
   · obtain ⟨n,hyn⟩:=(actualRawVerifierFormula_semI (basic_facts M (literalPAV03205 A P) (rawInputs M F y)) (literalPAV03205 A P) (rawInputs M F y) _).mp hy'
     have he:m=n:=token_count_from_lengthI (basic_facts M (literalPAV03205 A P) (rawInputs M F x))
       (literalPAV03205 A P) (rawInputs M F x) F m n hxm.1 hyn.1
     subst n;exact globalWitnessSameWidth3498 A P F x y m hxm hyn
   · change (M).length F=(M).one∧(M).bit A.zero F∧(M).length y=(M).one∧(M).bit A.zero y at hy'
     exact False.elim ((verifierNonempty3498 A P F x m hxm).1 hy'.1)
 · change (M).length F=(M).one∧(M).bit A.zero F∧(M).length x=(M).one∧(M).bit A.zero x at hx'
   rcases hvy with hy'|hy'
   · obtain ⟨n,hyn⟩:=(actualRawVerifierFormula_semI (basic_facts M (literalPAV03205 A P) (rawInputs M F y)) (literalPAV03205 A P) (rawInputs M F y) _).mp hy'
     exact False.elim ((verifierNonempty3498 A P F y n hyn).1 hx'.1)
   · change (M).length F=(M).one∧(M).bit A.zero F∧(M).length y=(M).one∧(M).bit A.zero y at hy'
     exact hx'.2.2.1.trans hy'.2.2.1.symm
#print axioms verifierNonempty3498
#print axioms globalWitnessSameWidth3498
#print axioms allWitnessesSameWidth3498
end ATG.PAResearch.L3498
