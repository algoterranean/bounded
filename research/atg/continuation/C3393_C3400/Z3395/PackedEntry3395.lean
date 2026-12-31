import WrapperEntry3395
import WrapAll3377
import RankCopies3237
namespace ATG.PAResearch.Z3395
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

def RowBits (f:DFormula)(ρ:A.Env)(q b e:A.α):Prop:=
  ∀r j,ltP A r (cnt A P q)→ltP A j (stride A P b)→
    ((M).bit (ATG.PAResearch.A3353.addr A P q b r j) e↔feval E (Arithmetic.push j (Arithmetic.push r ρ)) (rowBitD f))

include P in
theorem addrSearch(q b r j:A.α):ATG.PAResearch.A3353.addr A P q b r j=A.add (sCodeRow M q b r) j:=by
  unfold ATG.PAResearch.A3353.addr rowAddr2965 sCodeRow stride
  rw [scEq3005 A P]
  rfl

include P in
theorem actionSearch(q b r:A.α)(i:Nat):
    ATG.PAResearch.A3353.addr A P q b r (A.add b (num M (2*i)))=sAction M q b r (num M i)∧
    ATG.PAResearch.A3353.addr A P q b r (A.add b (num M (2*i+1)))=sc M (sAction M q b r (num M i)):=by
  rw [addrSearch A P,addrSearch A P]
  unfold sAction
  change A.add (sCodeRow M q b r) (A.add b (num M (2*i))) = A.add (sCodeRow M q b r) (A.add b (A.mul (num M 2) (num M i))) ∧ A.add (sCodeRow M q b r) (A.add b (num M (2*i+1))) = sc M (A.add (sCodeRow M q b r) (A.add b (A.mul (num M 2) (num M i))) )
  rw [←numMul2981 A P,scEq3005 A P,numSucc2973 A P,(C).addS,(C).addS]
  exact ⟨rfl,rfl⟩

include P in
theorem actionFromBits(f:DFormula)(ρ:A.Env)(q b e r:A.α)(v:RowVals A)
    (hb:ρ 1=b)(h:RowBits A P f ρ q b e)(hr:ltP A r (cnt A P q))
    (hv:RowRel A P f r ρ v)(hu:∀u,RowRel A P f r ρ u→u=v)
    (i a:Nat)(hi:i<6)(ha:a<3)(he:actVal A v i=num M a):
    pairAtI M e (sAction M q b r (num M i)) (num M a):=by
  obtain ⟨hh,hl⟩:=actionFit A P b (num M i) (numeralLt A P i 6 hi)
  unfold actionLocal at hh hl
  rw [←numMul2981 A P] at hh hl
  rw [←(C).addS,←numSucc2973 A P] at hl
  obtain ⟨hH,hL⟩:=actionSearch A P q b r i
  have bh:=h r (A.add b (num M (2*i))) hr hh
  have bl:=h r (A.add b (num M (2*i+1))) hr hl
  rw [hH,rowBitBy A P f _ r ρ v hv hu,hb,outputHigh A P v b i hi,he] at bh
  rw [hL,rowBitBy A P f _ r ρ v hv hu,hb,outputLow A P v b i hi,he] at bl
  have hne:∀x y:Nat,x≠y→num M x≠num M y:=fun x y hn hxy=>hn (numInj2981 A P hxy)
  interval_cases a
  · exact Or.inl ⟨rfl,fun hbit=>hne 0 2 (by decide) (bh.mp hbit),fun hbit=>hne 0 1 (by decide) (bl.mp hbit)⟩
  · exact Or.inr (Or.inl ⟨zero_add A C _,fun hbit=>hne 1 2 (by decide) (bh.mp hbit),bl.mpr rfl⟩)
  · exact Or.inr (Or.inr ⟨rfl,bh.mpr rfl,fun hbit=>hne 2 1 (by decide) (bl.mp hbit)⟩)

include P in
theorem destFromBits(f:DFormula)(ρ:A.Env)(q b e W r:A.α)(v:RowVals A)
    (hb:ρ 1=b)(hWidth:b=(M).length (A.succ q))(h:RowBits A P f ρ q b e)
    (hr:ltP A r (cnt A P q))(hR:RankLocal3229 A P q b W)
    (hv:RowRel A P f r ρ v)(hu:∀u,RowRel A P f r ρ u→u=v)
    (hd:leP A v.d (A.succ q)):
    ∀j,ltP A j b→((M).bit (A.add (sCodeRow M q b r) j) e↔rankBit3229 A P W b v.d j):=by
  obtain ⟨b',R,hb',hR',hBits⟩:=rankValidAll A P q
  have hh:b'=b:=hb'.trans hWidth.symm
  rw [hh] at hR' hBits
  intro j hj
  have he:=h r j hr (destFit A P b j hj)
  rw [addrSearch A P,rowBitBy A P f j r ρ v hv hu,hb,outputDest A P v b j hj] at he
  exact he.trans ((hBits v.d j ((lt_succ_le A C _ _).mpr hd) hj).symm.trans
    (rankCopies3237 A P R W q b v.d hR' hR hd j hj))

include P in
theorem initPackedRow(ρ:A.Env)(q b e W:A.α)(hQ:ρ 0=q)(hb:ρ 1=b)
    (hWidth:b=(M).length (A.succ q))(hWrap:q=wrapQ A P (ρ 2))
    (h:RowBits A P wrappedRowsD ρ q b e)(hR:RankLocal3229 A P q b W):
    InitRowCert A P q b e W:=by
  have h67:leP A (num M 67) q:=hWrap.symm ▸ wrapQLower A P (ρ 2)
  have hq:ltP A A.zero q:=lt_le_trans A C _ _ _ (numeralLt A P 0 67 (by decide)) h67
  have hr:ltP A A.zero (cnt A P q):=by
    unfold cnt
    have hm:=mul_lt_mono_left A C _ _ (num M 36) (numeralLt A P 0 36 (by decide)) hq
    rw [(C).mul0, mul_comm A C] at hm; exact hm
  have hs:ltP A A.zero (num M 2412):=numeralLt A P 0 2412 (by decide)
  obtain ⟨v,hvS,hd,ha,huS⟩:=staticLegalUnique A P q A.zero ρ hQ h67 hs
  have hv:RowRel A P wrappedRowsD A.zero ρ v:=(wrappedExact A P v A.zero ρ).mpr (Or.inl hvS)
  have hu:∀u,RowRel A P wrappedRowsD A.zero ρ u→u=v:=by
    intro u hu
    rcases (wrappedExact A P u A.zero ρ).mp hu with hS|hD
    · exact huS u hS
    · exact False.elim ((lt_not_le A C _ _ hs) (coreRowLarge A P u A.zero ρ hD))

  let v0:=staticVals A P q 0
  have hv0:RowRel A P wrappedRowsD A.zero ρ v0:=by
    apply (wrappedExact A P v0 A.zero ρ).mpr
    apply Or.inl
    exact (staticRowsExact A P v0 A.zero ρ).mpr ⟨0,by decide,rfl,by rw [hQ]⟩
  have he:v0=v:=hu v0 hv0
  have hvEq:v0=⟨(M).one,A.zero,num M 2,num M 2,(M).one,num M 2,A.zero⟩:=by
    unfold v0 staticVals staticDestV
    rcases initRowLiteral with ⟨ht,h0,h1,h2,h3,h4,h5⟩
    rw [ht,h0,h1,h2,h3,h4,h5]
    rw [if_pos (by decide : 1<68),show num M 1=(M).one from zero_add A C _]
    rfl
  have vd:v.d=(M).one:=congrArg RowVals.d (he.symm.trans hvEq)
  have hOne:leP A (M).one (A.succ q):=by rw [←vd];exact hd
  have hDest:=destFromBits A P wrappedRowsD ρ q b e W A.zero v hb hWidth h hr hR hv hu hd
  rw [vd] at hDest
  have hActs:∀i a:Nat,i<6→a<3→actVal A v i=num M a→pairAtI M e (sAction M q b A.zero (num M i)) (num M a):=
    fun i a hi ha=>actionFromBits A P wrappedRowsD ρ q b e A.zero v hb h hr hv hu i a hi ha
  have h2:=hActs 2 2 (by decide) (by decide) (by rw [←he,hvEq];rfl)
  have h5:=hActs 5 0 (by decide) (by decide) (by rw [←he,hvEq];rfl)
  refine ⟨hOne,hDest,h2,h5,?_,?_⟩
  · intro j hj
    obtain ⟨i,hi,heq⟩:=finiteIndex2973 A P j 2 (lt_le A _ _ hj)
    have hi':i<2:=by
      by_contra hn
      have he':i=2:=by omega
      rw [heq,he'] at hj
      exact lt_irrefl A C _ hj
    subst j
    interval_cases i
    · simpa [initWr,show num M 0=A.zero by rfl] using hActs 0 0 (by decide) (by decide) (by rw [←he,hvEq];rfl)
    · have hn:num M 1≠A.zero:=fun h=>by have hh:=numInj2981 A P (show num M 1=num M 0 from h);omega
      simpa [initWr,hn] using hActs 1 2 (by decide) (by decide) (by rw [←he,hvEq];rfl)
  · intro j hj
    obtain ⟨i,hi,heq⟩:=finiteIndex2973 A P j 2 (lt_le A _ _ hj)
    have hi':i<2:=by
      by_contra hn
      have he':i=2:=by omega
      rw [heq,he'] at hj
      exact lt_irrefl A C _ hj
    subst j
    interval_cases i
    · rw [scEq3005 A P,←numSucc2973 A P]
      change pairAtI M e (sAction M q b A.zero (A.add (num M 3) (num M _))) _
      rw [←numAdd2973 A P]
      simpa [initMv,show num M 0=A.zero by rfl,show num M 1=(M).one from zero_add A C _] using hActs 3 1 (by decide) (by decide) (by rw [←he,hvEq];exact (zero_add A C _).symm)
    · have hn:num M 1≠A.zero:=fun h=>by have hh:=numInj2981 A P (show num M 1=num M 0 from h);omega
      rw [scEq3005 A P,←numSucc2973 A P]
      change pairAtI M e (sAction M q b A.zero (A.add (num M 3) (num M _))) _
      rw [←numAdd2973 A P]
      simpa [initMv,hn] using hActs 4 2 (by decide) (by decide) (by rw [←he,hvEq];rfl)

-- Exact compiled row graph + actual search-body history: no local row
-- certificate or core-ready premise needed for entry into the width scanner.
include P in
theorem actualPackedWidthEntry(ρ:A.Env)(q b n T e W F:A.α)
    (hQ:ρ 0=q)(hb:ρ 1=b)(hWidth:b=(M).length (A.succ q))
    (hWrap:q=wrapQ A P (ρ 2))
    (h:RowBits A P wrappedRowsD ρ q b e)
    (hBody:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search))
    (hR:RankLocal3229 A P q b W)(ht:ltP A A.zero T):
    SFrame A P q b n T (sc M A.zero) (M).one (M).one W (initH A P) (initV A P)∧
      (M).bit (sOutLen M q b n T (sc M A.zero) A.zero) W:=by
  have h67:leP A (num M 67) q:=hWrap.symm ▸ wrapQLower A P (ρ 2)
  have hq:ltP A A.zero q:=lt_le_trans A C _ _ _ (numeralLt A P 0 67 (by decide)) h67
  exact wrapperWidthEntry A P q b n T e W F hBody hR hq ht
    (initPackedRow A P ρ q b e W hQ hb hWidth hWrap h hR)

#print axioms actualPackedWidthEntry
#print axioms addrSearch
#print axioms actionSearch
#print axioms actionFromBits
#print axioms destFromBits
#print axioms initPackedRow
end ATG.PAResearch.Z3395
