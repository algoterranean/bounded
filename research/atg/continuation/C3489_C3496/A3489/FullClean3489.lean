import CleanInduct3489
import GridRead3452
namespace ATG.PAResearch.A3489
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3481
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
variable(D:CleanData3489 A P)
def cleanTime3489(start L:A.α):A.α:=A.add (A.succ (A.add start L)) L
include P in
theorem fullCleanup3489(start L:A.α)
 (hEnd:leP A (cleanTime3489 A start L) D.T)
 (hf:FindFrame3489 A P D start (A.succ A.zero))
 (hleft:D.V A.zero=num M 2)(hright:D.V (A.succ L)=num M 2)
 (hbin:∀p,ltP A A.zero p→ltP A p (A.succ L)→D.V p=A.zero∨D.V p=num M 1)
 (hblank:∀p,ltP A (A.succ L) p→D.V p=A.zero):
 OriginFrame3481 A P (cq3489 A P D) (cb3489 A P D) D.n D.T (cleanTime3489 A start L)
  (originState3481 A P D.q0 D.side.val D.sg) D.h D.mx D.K D.U D.r D.a D.B D.out D.W ∧
 (∀j,ltP A j D.out→((M).bit (sOutBit M (cq3489 A P D) (cb3489 A P D) D.n D.T start j) D.W↔
  (M).bit (sOutBit M (cq3489 A P D) (cb3489 A P D) D.n D.T (cleanTime3489 A start L) j) D.W)):=by
 have hb:OldScratch3489 A P D start:=by
   intro x hx
   have htape:=hf.1.2.2 A.zero (numeralLt A P 0 2 (by decide))
   simpa [fv3489,fullV3489] using htape.2.2 x hx
 have ht:ltP A (A.add start L) D.T:=lt_le_trans A C _ _ _ (lt_self_succ A C _)
   (le_trans A C _ _ _ (add_ge_left A _ _) hEnd)
 have hscan:=findAll3489 A P D L start start hb (lt_le A _ _ ht) hf hbin
 have hturn:=turnWipe3489 A P D (A.add start L) L ht hscan hright hblank
 have hclean:=wipeAll3489 A P D L (A.succ (A.add start L)) start hb hEnd hturn hbin
 refine ⟨wipeOrigin3489 A P D _ hclean hleft,?_⟩
 have he:A.add start (A.succ (A.add L L))=cleanTime3489 A start L:=by
   unfold cleanTime3489;rw [(C).addS,succ_add A C,add_assoc A C]
 have hp:leP A (A.add start (A.succ (A.add L L))) D.T:=by rw [he];exact hEnd
 obtain ⟨_,_,_,_,hbits⟩:=outputPrefixEnd3463 A P (cq3489 A P D) (cb3489 A P D) D.n D.T start D.out D.W
   (A.succ (A.add L L)) D.e D.F D.ctx.body hp D.ho hf.2
 rw [he] at hbits;exact hbits

-- The source scratch-grid grammar supplies every delimiter/data/tail
-- premise; no need to assume a successful cleanup row separately.
include P in
theorem matchedGridCleanup3489(start sq sb sn sT si sW cols:A.α)
 (hg:GridMatches3452 A P sq sb sn sT si sW cols D.V)
 (hEnd:leP A (cleanTime3489 A start (A.mul (num M 15) cols)) D.T)
 (hf:FindFrame3489 A P D start (A.succ A.zero)):
 OriginFrame3481 A P (cq3489 A P D) (cb3489 A P D) D.n D.T
  (cleanTime3489 A start (A.mul (num M 15) cols))
  (originState3481 A P D.q0 D.side.val D.sg) D.h D.mx D.K D.U D.r D.a D.B D.out D.W ∧
 (∀j,ltP A j D.out→((M).bit (sOutBit M (cq3489 A P D) (cb3489 A P D) D.n D.T start j) D.W↔
  (M).bit (sOutBit M (cq3489 A P D) (cb3489 A P D) D.n D.T (cleanTime3489 A start (A.mul (num M 15) cols)) j) D.W)):=by
 exact fullCleanup3489 A P D start _ hEnd hf hg.1 hg.2.1
   (fun p hp hlt=>gridInteriorBinary3452 A P sq sb sn sT si sW cols p D.V hg hp hlt) hg.2.2.2

#print axioms fullCleanup3489
#print axioms matchedGridCleanup3489
end ATG.PAResearch.A3489
