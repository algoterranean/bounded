import RowPlan3237
import Freeze3237
import ControlPatch3237
namespace ATG.PAResearch.L3245
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3237
open ATG.TwoSorted
open Arithmetic (feval beta)
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "B" => expanded_beta A C

-- All work offsets are the original big-endian two-bit tape fields.
def headOffT3245(HB ZS j p:PATerm):PATerm:=.add HB (.add (.mul j ZS) p)
def cellOffT3245(CB ZS j p r:PATerm):PATerm:=
  .add CB (.add (.mul twoT (.add (.mul j ZS) p)) r)
def rowAddrT3245(base width i off:PATerm):PATerm:=.add (.add base (.mul i width)) off

-- Free [off,i,HB,CB,ZS,base,width,srcI,W,oa,ob,na,nb,wa,wb].
-- Existential j,p: exact one-hot head position read from paid beta arrays.
def headRule3245:DFormula:=.ex (.ex
  (dand (dlt (.var 1) (nTerm3101 5))
   (dand (dlt (.var 0) (.var 6))
    (dand (.eq (.var 2) (headOffT3245 (.var 4) (.var 6) (.var 1) (.var 0)))
      (dbeta (.var 13) (.var 14) (.var 1) (.var 0))))))

-- work cell raw trit bit offset r: high bit iff wr=2, low iff wr=1.
def writeBitD3245(r w:PATerm):DFormula:=
  dor (dand (.eq r .zero) (.eq w twoT))
      (dand (.eq r (.succ .zero)) (.eq w (.succ .zero)))
-- Existential j,p,r,old,wr; inner [wr,old,r,p,j,off,i,HB,CB,ZS,base,width,srcI,W,oa,ob,na,nb,wa,wb].
def cellRule3245:DFormula:=.ex (.ex (.ex (.ex (.ex
  (dand (dlt (.var 4) (nTerm3101 5))
   (dand (dlt (.var 3) (.var 9))
    (dand (dlt (.var 2) twoT)
     (dand (.eq (.var 5) (cellOffT3245 (.var 8) (.var 9) (.var 4) (.var 3) (.var 2)))
      (dand (dbeta (.var 14) (.var 15) (.var 4) (.var 1))
       (dand (dbeta (.var 18) (.var 19) (.var 4) (.var 0))
        (dor (dand (.eq (.var 3) (.var 1)) (writeBitD3245 (.var 2) (.var 0)))
          (dand (.neg (.eq (.var 3) (.var 1)))
            (bitD (.var 13) (rowAddrT3245 (.var 10) (.var 11) (.var 12) (.var 5)))))))))))))))
def workRule3245:DFormula:=dor headRule3245 cellRule3245
def workParams3245(HB CB ZS base width srcI W oa ob na nb wa wb:A.α):A.Env
  | 0=>HB | 1=>CB | 2=>ZS | 3=>base | 4=>width | 5=>srcI | 6=>W
  | 7=>oa | 8=>ob | 9=>na | 10=>nb | 11=>wa | _=>wb
def HeadRuleI3245(off HB ZS na nb:A.α):Prop:=
  ∃j p,ltP A j (num M 5)∧ltP A p ZS∧
    off=A.add HB (A.add (A.mul j ZS) p)∧p=beta E na nb j
def WriteBitI3245(r wr:A.α):Prop:=(r=A.zero∧wr=num M 2)∨(r=oneA A∧wr=oneA A)
def CellRuleI3245(off CB ZS base width srcI W oa ob wa wb:A.α):Prop:=
  ∃j p r,ltP A j (num M 5)∧ltP A p ZS∧ltP A r (num M 2)∧
    off=A.add CB (A.add (A.mul (num M 2) (A.add (A.mul j ZS) p)) r)∧
      ((p=beta E oa ob j∧WriteBitI3245 A P r (beta E wa wb j))∨
       (p≠beta E oa ob j∧(M).bit (rowAddr2965 A base width srcI off) W))
include P in
theorem headRuleExact3245(off i HB CB ZS base width srcI W oa ob na nb wa wb:A.α):
    feval E (Arithmetic.push off (Arithmetic.push i (workParams3245 A HB CB ZS base width srcI W oa ob na nb wa wb))) headRule3245↔
    HeadRuleI3245 A P off HB ZS na nb:=by
  unfold headRule3245 HeadRuleI3245
  change (∃j p,feval E (Arithmetic.push p (Arithmetic.push j (Arithmetic.push off (Arithmetic.push i
    (workParams3245 A HB CB ZS base width srcI W oa ob na nb wa wb))))) (dand _ _))↔_
  apply exists_congr;intro j;apply exists_congr;intro p
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,
    Arithmetic.dlt_eval E H,nTermEval3101 A P,Arithmetic.dbeta_eval E H]
  rfl
include P in
theorem cellRuleExact3245(off i HB CB ZS base width srcI W oa ob na nb wa wb:A.α):
    feval E (Arithmetic.push off (Arithmetic.push i (workParams3245 A HB CB ZS base width srcI W oa ob na nb wa wb))) cellRule3245↔
    CellRuleI3245 A P off CB ZS base width srcI W oa ob wa wb:=by
  unfold cellRule3245 CellRuleI3245
  change (∃j p r old wr,feval E (Arithmetic.push wr (Arithmetic.push old (Arithmetic.push r (Arithmetic.push p
    (Arithmetic.push j (Arithmetic.push off (Arithmetic.push i (workParams3245 A HB CB ZS base width srcI W oa ob na nb wa wb)))))))) (dand _ _))↔_
  apply exists_congr;intro j;apply exists_congr;intro p;apply exists_congr;intro r
  simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,nTermEval3101 A P,Arithmetic.dbeta_eval E H,
    Arithmetic.dor_eval,writeBitD3245,bitD_internal E H Q]
  change (∃old wr,ltP A j (num M 5)∧ltP A p ZS∧ltP A r (twoA A)∧
     off=A.add CB (A.add (A.mul (twoA A) (A.add (A.mul j ZS) p)) r)∧
     old=beta E oa ob j∧wr=beta E wa wb j∧
     ((p=old∧((r=A.zero∧wr=twoA A)∨(r=oneA A∧wr=oneA A)))∨
       (p≠old∧(M).bit (rowAddr2965 A base width srcI off) W)))↔_
  rw [←numTwo2965 A P]
  constructor
  · rintro ⟨old,wr,hj,hp,hr,he,rfl,rfl,hbit⟩
    exact ⟨hj,hp,hr,he,hbit⟩
  · rintro ⟨hj,hp,hr,he,hbit⟩
    exact ⟨_,_,hj,hp,hr,he,rfl,rfl,hbit⟩
#print axioms cellRuleExact3245
#print axioms headRuleExact3245
end ATG.PAResearch.L3245
