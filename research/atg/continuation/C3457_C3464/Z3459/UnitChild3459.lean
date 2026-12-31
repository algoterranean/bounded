import UnitWord3459
import PhysicalConcat3451
import RebindFrame3455
import ClearTape3455
namespace ATG.PAResearch.Z3459
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3443 ATG.PAResearch.Z3451
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith
set_option maxHeartbeats 15000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- The physical input length n is frozen for all rounds. The current
-- appended query F may already be longer (k=3N); subsequent signed unit
-- B has arbitrary internal variable index v and either polarity.
include P in
theorem clearUnitChild3459(q b n T row s ip h mx k N F r v pol B out W cap:A.α)
    (hk:k=A.mul (nv M 3) N)
    (hF:@RawHead3331 M F N)(hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcap:MaxName3331 (GlobalRawCode M F N) cap)
    (hp:pol=A.zero∨pol=oneA A)(hv:leP A v cap)(hr:leP A r mx)
    (hunit:UnitWord3459 A P v pol B)
    (hpay:leP A (A.add (appendBase3447 A mx k) (unitLength3459 A P v)) T)
    (hf:ClearFrame A P q b n T row s ip h mx k F r (unitLength3459 A P v) B out W):
    ∃U,QuerySlice3443 A P q b n T row mx (A.add k (unitLength3459 A P v)) W U∧
      MarkedConcat3443 A P k (unitLength3459 A P v) F B U∧
      ReboundFrame A P q b n T row s ip h mx (A.add k (unitLength3459 A P v)) U r out W∧
      @RawHead3331 M U (A.add N (unitTokens3459 A P v))∧
      GlobalRawGrammar M (GlobalRawCode M U (A.add N (unitTokens3459 A P v))) (A.add N (unitTokens3459 A P v))∧
      MaxName3331 (GlobalRawCode M U (A.add N (unitTokens3459 A P v))) cap∧
      (∀a,GlobalRawVerifier M U a (A.add N (unitTokens3459 A P v))↔
        GlobalRawVerifier M F a N∧((M).bit v a↔pol=oneA A))∧
      (∀U',QuerySlice3443 A P q b n T row mx (A.add k (unitLength3459 A P v)) W U'→U'=U):=by
  obtain ⟨_,hOld,hNew,_,_,_,_⟩:=clearFullTape3455 A P q b n T row s ip h mx k F r (unitLength3459 A P v) B out W hr hpay hf
  obtain ⟨U,hread,hcat,huniq⟩:=physicalConcatRead3451 A P q b n T row mx k F (unitLength3459 A P v) B W hOld hNew
  have hReb:ReboundFrame A P q b n T row s ip h mx (A.add k (unitLength3459 A P v)) U r out W:=
    (rebindClearFrame3455 A P q b n T row s ip h mx k F r (unitLength3459 A P v) B U out W hr hcat.2.2.1 hcat.2.2.2).mp hf
  have hcat':MarkedConcat3443 A P (A.mul (nv M 3) N) (A.mul (nv M 3) (A.add v (nv M 5))) F B U:=by
    rw [←hk];exact hcat
  have hCode:∀j c,SignedUnit3331 M v pol j c→RawCodeI M B j c:=fun j c ht=>unitWordCode3459 A P v pol B j c hunit ht
  have hhead:=concatenatedHead3451 A P F B U N (unitTokens3459 A P v) hcat'
  obtain ⟨hg',hcap'⟩:=concatenatedUnitGrammar3451 A P F B U N v pol cap hg hcap hp hv hCode hcat'
  have hval(a:A.α):GlobalRawVerifier M U a (A.add N (unitTokens3459 A P v))↔
    GlobalRawVerifier M F a N∧((M).bit v a↔pol=oneA A):=
    concatenatedUnitVal3451 A P F B U a N v pol cap hF hg hcap hp hv hCode hcat'
  exact ⟨U,hread,hcat,hReb,hhead,hg',hcap',hval,huniq⟩

-- If the chosen bit was false, the actual physical next query is the
-- exact zero-prefix extension in the historical raw verifier relation.
include P in
theorem clearNegativeUnit3459(q b n T row s ip h mx k N F r v B out W cap:A.α)
    (hk:k=A.mul (nv M 3) N)
    (hF:@RawHead3331 M F N)(hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hcap:MaxName3331 (GlobalRawCode M F N) cap)
    (hv:leP A v cap)(hr:leP A r mx)(hunit:UnitWord3459 A P v A.zero B)
    (hpay:leP A (A.add (appendBase3447 A mx k) (unitLength3459 A P v)) T)
    (hf:ClearFrame A P q b n T row s ip h mx k F r (unitLength3459 A P v) B out W):
    ∃U,ReboundFrame A P q b n T row s ip h mx (A.add k (unitLength3459 A P v)) U r out W∧
      @RawHead3331 M U (A.add N (unitTokens3459 A P v))∧
      GlobalRawGrammar M (GlobalRawCode M U (A.add N (unitTokens3459 A P v))) (A.add N (unitTokens3459 A P v))∧
      MaxName3331 (GlobalRawCode M U (A.add N (unitTokens3459 A P v))) cap∧
      (∀a,GlobalRawVerifier M U a (A.add N (unitTokens3459 A P v))↔
          GlobalRawVerifier M F a N∧¬(M).bit v a):=by
  obtain ⟨U,_,_,hReb,hHead,hG,hMax,hval,_⟩:=clearUnitChild3459 A P q b n T row s ip h mx k N F r v A.zero B out W cap hk hF hg hcap (Or.inl rfl) hv hr hunit hpay hf
  have hz:A.zero≠oneA A:=fun he=>(C).noZero _ he.symm
  exact ⟨U,hReb,hHead,hG,hMax,fun a=>by simpa [hz] using hval a⟩

#print axioms clearUnitChild3459
#print axioms clearNegativeUnit3459
end ATG.PAResearch.Z3459
