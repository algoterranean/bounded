import WorkRule3245
import OutputRead3379
import GrammarBits3085
namespace ATG.PAResearch.ROOT3407
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.Z3379
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
-- Free [off,i,HB,CB,ZS,base,width,srcI,W,oa,ob,na,nb,wa,wb,OB,oldL,newL,act].
def outParams3407(HB CB ZS base width srcI W oa ob na nb wa wb OB oldL newL act:A.α):A.Env
  | 0=>HB | 1=>CB | 2=>ZS | 3=>base | 4=>width | 5=>srcI | 6=>W
  | 7=>oa | 8=>ob | 9=>na | 10=>nb | 11=>wa | 12=>wb
  | 13=>OB | 14=>oldL | 15=>newL | _=>act
-- One-hot length; previous bits retained; actual emit-true trit writes 1,
-- all remaining coordinates zero (including emit-false and silent).
def outRule3407:DFormula:=
  dor (.eq (.var 0) (.add (.var 15) (.var 17)))
     (.ex (dand (dlt (.var 0) (.var 5))
       (dand (.eq (.var 1) (.add (.var 16) (.add (.var 5) (.var 0))))
        (dor (dand (dlt (.var 0) (.var 17))
           (bitD (.var 9) (rowAddrT3245 (.var 6) (.var 7) (.var 8) (.var 1))))
          (dand (.eq (.var 0) (.var 17)) (.eq (.var 19) twoT))))))
def OutRel3407(off OB ZS base width srcI W oldL newL act:A.α):Prop:=
  off=A.add OB newL∨∃j,ltP A j ZS∧off=A.add OB (A.add ZS j)∧
    ((ltP A j oldL∧(M).bit (rowAddr2965 A base width srcI off) W)∨(j=oldL∧act=num M 2))
include P in
theorem outRuleExact3407(off i HB CB ZS base width srcI W oa ob na nb wa wb OB oldL newL act:A.α):
    feval E (Arithmetic.push off (Arithmetic.push i (outParams3407 A HB CB ZS base width srcI W oa ob na nb wa wb OB oldL newL act))) outRule3407↔
    OutRel3407 A P off OB ZS base width srcI W oldL newL act:=by
  unfold outRule3407 OutRel3407
  rw [Arithmetic.dor_eval]
  apply or_congr Iff.rfl
  change (∃j,feval E (Arithmetic.push j (Arithmetic.push off (Arithmetic.push i
    (outParams3407 A HB CB ZS base width srcI W oa ob na nb wa wb OB oldL newL act)))) (dand _ _))↔_
  apply exists_congr;intro j
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.dor_eval,
    Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,bitD_internal E H Q]
  change (ltP A j ZS∧off=A.add OB (A.add ZS j)∧
    ((ltP A j oldL∧(M).bit (rowAddr2965 A base width srcI off) W)∨(j=oldL∧act=twoA A)))↔_
  rw [←numTwo2965 A P]
include P in
theorem outRelLower3407(off OB ZS base width srcI W oldL newL act:A.α)
    (h:OutRel3407 A P off OB ZS base width srcI W oldL newL act):leP A OB off:=by
  rcases h with rfl|⟨j,_,rfl,_⟩ <;> exact add_ge_left A _ _
include P in
theorem outLenOffset3407(OB ZS base width srcI W oldL newL act p:A.α)
    (hp:ltP A p ZS):
    OutRel3407 A P (A.add OB p) OB ZS base width srcI W oldL newL act↔p=newL:=by
  constructor
  · rintro (he|⟨j,_,he,_⟩)
    · exact add_cancel_left A C _ _ _ he
    · have he':p=A.add ZS j:=add_cancel_left A C _ _ _ he
      have hge:leP A ZS p:=by rw [he']; exact add_ge_left A _ _
      exact False.elim (lt_not_le A C _ _ hp hge)
  · intro he;exact Or.inl (congrArg (A.add OB) he)
include P in
theorem outBitOffset3407(OB ZS base width srcI W oldL newL act p:A.α)
    (hp:ltP A p ZS)(hnew:ltP A newL ZS):
    OutRel3407 A P (A.add OB (A.add ZS p)) OB ZS base width srcI W oldL newL act↔
      ((ltP A p oldL∧(M).bit (rowAddr2965 A base width srcI (A.add OB (A.add ZS p))) W)∨
        (p=oldL∧act=num M 2)):=by
  constructor
  · rintro (he|⟨j,_,he,h⟩)
    · have he':A.add ZS p=newL:=add_cancel_left A C _ _ _ he
      have hge:leP A ZS newL:=by rw [←he'];exact add_ge_left A _ _
      exact False.elim (lt_not_le A C _ _ hnew hge)
    · have he':p=j:=add_cancel_left A C _ _ _ (add_cancel_left A C _ _ _ he)
      subst j; exact h
  · intro h;exact Or.inr ⟨p,hp,rfl,h⟩
#print axioms outRuleExact3407
#print axioms outRelLower3407
#print axioms outLenOffset3407
#print axioms outBitOffset3407
end ATG.PAResearch.ROOT3407
