import RowPlan3237
import Freeze3237
import ControlPatch3237
namespace ATG.PAResearch.D3404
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
def headOffT3404(HB ZS j p:PATerm):PATerm:=.add HB (.add (.mul j ZS) p)
def cellOffT3404(CB ZS j p r:PATerm):PATerm:=
  .add CB (.add (.mul twoT (.add (.mul j ZS) p)) r)
def rowAddrT3404(base width i off:PATerm):PATerm:=.add (.add base (.mul i width)) off

-- Free [off,i,HB,CB,ZS,base,width,srcI,W,oa,ob,na,nb,wa,wb].
-- Existential j,p: exact one-hot head position read from paid beta arrays.
def headRule3404:DFormula:=.ex (.ex
  (dand (dlt (.var 1) (nTerm3101 2))
   (dand (dlt (.var 0) (.var 6))
    (dand (.eq (.var 2) (headOffT3404 (.var 4) (.var 6) (.var 1) (.var 0)))
      (dbeta (.var 13) (.var 14) (.var 1) (.var 0))))))

-- work cell raw trit bit offset r: high bit iff wr=2, low iff wr=1.
def writeBitD3404(r w:PATerm):DFormula:=
  dor (dand (.eq r .zero) (.eq w twoT))
      (dand (.eq r (.succ .zero)) (.eq w (.succ .zero)))
-- Existential j,p,r,old,wr; inner [wr,old,r,p,j,off,i,HB,CB,ZS,base,width,srcI,W,oa,ob,na,nb,wa,wb].
def cellRule3404:DFormula:=.ex (.ex (.ex (.ex (.ex
  (dand (dlt (.var 4) (nTerm3101 2))
   (dand (dlt (.var 3) (.var 9))
    (dand (dlt (.var 2) twoT)
     (dand (.eq (.var 5) (cellOffT3404 (.var 8) (.var 9) (.var 4) (.var 3) (.var 2)))
      (dand (dbeta (.var 14) (.var 15) (.var 4) (.var 1))
       (dand (dbeta (.var 18) (.var 19) (.var 4) (.var 0))
        (dor (dand (.eq (.var 3) (.var 1)) (writeBitD3404 (.var 2) (.var 0)))
          (dand (.neg (.eq (.var 3) (.var 1)))
            (bitD (.var 13) (rowAddrT3404 (.var 10) (.var 11) (.var 12) (.var 5)))))))))))))))
def workRule3404:DFormula:=dor headRule3404 cellRule3404
def workParams3404(HB CB ZS base width srcI W oa ob na nb wa wb OB oldL newL act:A.α):A.Env
  | 0=>HB | 1=>CB | 2=>ZS | 3=>base | 4=>width | 5=>srcI | 6=>W
  | 7=>oa | 8=>ob | 9=>na | 10=>nb | 11=>wa | 12=>wb | 13=>OB | 14=>oldL | 15=>newL | _=>act
def HeadRuleI3404(off HB ZS na nb:A.α):Prop:=
  ∃j p,ltP A j (num M 2)∧ltP A p ZS∧
    off=A.add HB (A.add (A.mul j ZS) p)∧p=beta E na nb j
def WriteBitI3404(r wr:A.α):Prop:=(r=A.zero∧wr=num M 2)∨(r=oneA A∧wr=oneA A)
def CellRuleI3404(off CB ZS base width srcI W oa ob wa wb:A.α):Prop:=
  ∃j p r,ltP A j (num M 2)∧ltP A p ZS∧ltP A r (num M 2)∧
    off=A.add CB (A.add (A.mul (num M 2) (A.add (A.mul j ZS) p)) r)∧
      ((p=beta E oa ob j∧WriteBitI3404 A P r (beta E wa wb j))∨
       (p≠beta E oa ob j∧(M).bit (rowAddr2965 A base width srcI off) W))
include P in
theorem headRuleExact3404(off i HB CB ZS base width srcI W oa ob na nb wa wb OB oldL newL act:A.α):
    feval E (Arithmetic.push off (Arithmetic.push i (workParams3404 A HB CB ZS base width srcI W oa ob na nb wa wb OB oldL newL act))) headRule3404↔
    HeadRuleI3404 A P off HB ZS na nb:=by
  unfold headRule3404 HeadRuleI3404
  change (∃j p,feval E (Arithmetic.push p (Arithmetic.push j (Arithmetic.push off (Arithmetic.push i
    (workParams3404 A HB CB ZS base width srcI W oa ob na nb wa wb OB oldL newL act))))) (dand _ _))↔_
  apply exists_congr;intro j;apply exists_congr;intro p
  rw [Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H,
    Arithmetic.dlt_eval E H,nTermEval3101 A P,Arithmetic.dbeta_eval E H]
  rfl
include P in
theorem cellRuleExact3404(off i HB CB ZS base width srcI W oa ob na nb wa wb OB oldL newL act:A.α):
    feval E (Arithmetic.push off (Arithmetic.push i (workParams3404 A HB CB ZS base width srcI W oa ob na nb wa wb OB oldL newL act))) cellRule3404↔
    CellRuleI3404 A P off CB ZS base width srcI W oa ob wa wb:=by
  unfold cellRule3404 CellRuleI3404
  change (∃j p r old wr,feval E (Arithmetic.push wr (Arithmetic.push old (Arithmetic.push r (Arithmetic.push p
    (Arithmetic.push j (Arithmetic.push off (Arithmetic.push i (workParams3404 A HB CB ZS base width srcI W oa ob na nb wa wb OB oldL newL act)))))))) (dand _ _))↔_
  apply exists_congr;intro j;apply exists_congr;intro p;apply exists_congr;intro r
  simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,nTermEval3101 A P,Arithmetic.dbeta_eval E H,
    Arithmetic.dor_eval,writeBitD3404,bitD_internal E H Q]
  change (∃old wr,ltP A j (num M 2)∧ltP A p ZS∧ltP A r (twoA A)∧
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
#print axioms cellRuleExact3404
#print axioms headRuleExact3404
end ATG.PAResearch.D3404
