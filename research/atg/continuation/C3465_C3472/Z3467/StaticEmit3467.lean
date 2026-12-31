import StaticStep3401
namespace ATG.PAResearch.Z3467
open ATG.PAResearch.A3401
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3229 ATG.PAResearch.L3237 ATG.PAResearch.L3245 ATG.PAResearch.L3269
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3353 ATG.PAResearch.A3361 ATG.PAResearch.A3369 ATG.PAResearch.A3377
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem staticEmitStep3467(ρ:A.Env)(q b n T i e W F ip ip' k:A.α)
    (s a w v:Nat)(H H':A.α→A.α)(V V':A.α→A.α→A.α)
    (hQ:ρ 0=q)(hb:ρ 1=b)(hWidth:b=(M).length (A.succ q))(hq:leP A (num M 67) q)
    (hBits:RowBits A P wrappedRowsD ρ q b e)(hR:RankLocal3229 A P q b W)
    (hBody:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (dynamicBodyFormula .search))
    (ht:ltP A i T)(hs:s<67)(ha:a<4)(hw:w<3)(hv:v<3)
    (hFrame:SFrame A P q b n T i (num M s) ip W H V)(hIp:leP A ip (sc M n))
    (hInput:inputSymbolI M n ip (num M a) F)
    (hW:V (num M 0) (H (num M 0))=num M w)(hV:V (num M 1) (H (num M 1))=num M v)
    (hIMove:inputMoveI M ip ip' (num M (staticAction (scanN s a w v) 2)) (sc M n))
    (hHead:∀j,ltP A j (num M 2)→moveI M (H j) (H' j) (rowMv A P (scanN s a w v) j))
    (hNew:∀j p,ltP A j (num M 2)→leP A p T→
       (p=H j→V' j p=rowWr A P (scanN s a w v) j)∧(p≠H j→V' j p=V j p))
    (emit:Bool)(hEmit:staticAction (scanN s a w v) 5=(if emit then 2 else 1))
    (hk:leP A k T)(hOut:(M).bit (sOutLen M q b n T i k) W):
    SFrame A P q b n T (sc M i) (staticDestV A P q (scanN s a w v)) ip' W H' V'∧
      leP A (sc M k) T∧(M).bit (sOutLen M q b n T (sc M i) (sc M k)) W∧
      ((M).bit (sOutBit M q b n T (sc M i) k) W↔emit=true)∧
      (∀j,ltP A j k→((M).bit (sOutBit M q b n T i j) W↔(M).bit (sOutBit M q b n T (sc M i) j) W)):=by
  let I:=scanN s a w v
  have hI:I<2412:=by unfold I scanN;omega
  have hstate:ltP A (num M s) q:=lt_le_trans A C _ _ _ (numeralLt A P s 67 hs) hq
  obtain ⟨_,_,_,_,_,hShapes,hSteps⟩:=(searchBody_exact A P q b n T e W F).mp hBody
  have hShape:=hShapes i (lt_le A _ _ ht)
  obtain ⟨hn,hi,hwk,ho⟩:=searchSelected A P q b n T i (num M s) ip (num M a) (num M w) (num M v) e W F H V hstate hShape (hSteps i ht) hFrame hIp hInput hW hV
  rw [staticScanNum A P] at hn hi hwk ho
  obtain ⟨hd,hDest,hActs⟩:=staticPackedCert A P ρ q b e W I hQ hb hWidth hq hBits hR hI
  have hS:=sDestination A P q b n T i (num M I) e W (staticDestV A P q I) hR hd hn hDest
  have hAdv:=searchFrameAdvance A P q b n T i (num M I) e W (num M s) (staticDestV A P q I) ip ip' (num M (staticAction I 2))
     H H' (rowWr A P I) (rowMv A P I) V V' hFrame hShape hS hi (hActs 2 (by decide)) hIMove hwk
     (staticWrCert A P q b e I hActs) (staticMvCert A P q b e I hActs) hHead hNew
  have hact:=hActs 5 (by decide)
  rw [show staticAction I 5=(if emit then 2 else 1) from hEmit] at hact
  exact ⟨hAdv,emitZeroOne_exact A P q b n T i (num M I) e W k emit hShape.2.2.2 ho hk hOut hact⟩

#print axioms staticEmitStep3467
end ATG.PAResearch.Z3467
