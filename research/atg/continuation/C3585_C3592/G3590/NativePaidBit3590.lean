import HorizonFiber3582
import PaperIIConventionalNPBridge
import PaperIIPCMRecordSlices
namespace G3510
open ATG.PaperII ATG.PaperII.PCMKernelClosure ATG.PaperII.PCMWordCompFull
open ATG.PaperII.PCMRecordFields ATG.PaperII.PCMRecordCompose ATG.PaperII.PCMRecordHeadStep
open ATG.PaperII.PCMRecordSlices ATG.PaperII.ConventionalSDWords
open PaperI.Native PNP.Complexity PNP.TM PNP.Strings PNP.Problems
open PaperI.RawSearchDecisionCompiler
open ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 3000000

-- Only need exact projections on genuine SD tuples. No strict decoder
-- or generic intrinsic-code→native realizer is imported.
def sdHead3590:Word→Word:=bits false 0
def sdTail3590:Word→Word:=bits true 0
def sd1_3590 (w:Word):Word:=sdHead3590 (sdTail3590 w)
def sd2_3590 (w:Word):Word:=sdHead3590 (sdTail3590 (sdTail3590 w))
def sd3_3590 (w:Word):Word:=sdHead3590 (sdTail3590 (sdTail3590 (sdTail3590 w)))
theorem sdHead_rep3590:WRep sdHead3590:=bits_rep false
theorem sdTail_rep3590:WRep sdTail3590:=bits_rep true
theorem sd1_rep3590:WRep sd1_3590:=wordComp sdHead3590 sdTail3590 sdHead_rep3590 sdTail_rep3590
theorem sd2_rep3590:WRep sd2_3590:=wordComp sd1_3590 _ sd1_rep3590 sdTail_rep3590
theorem sd3_rep3590:WRep sd3_3590:=wordComp sd2_3590 _ sd2_rep3590 sdTail_rep3590

def sdInput3590 (J E F T:Nat):Word:=encodeSD J.bits (encodeSD E.bits (encodeSD F.bits (encodeSD T.bits [])))
def nativeFields3590:Word→Word:=packFields [sd1_3590,sd2_3590,sd3_3590]
theorem nativeFields_rep3590:WRep nativeFields3590:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact sd1_rep3590
  · exact sd2_rep3590
  · exact sd3_rep3590

theorem sd_fields_exact3590 (J E F T:Nat):
    sdHead3590 (sdInput3590 J E F T)=J.bits∧
      nativeFields3590 (sdInput3590 J E F T)=payTuple3582 E F T:=by
  unfold sdHead3590 nativeFields3590 packFields sd3_3590 sd2_3590 sd1_3590 sdTail3590 sdInput3590 payTuple3582
  simp [sdHead3590,sdTail3590,encode_bits]

def traceQueryPayload3590 (g:Word→Word)(w:Word):Word:=g (nativeFields3590 w)
def traceQuerySuffix3590 (g:Word→Word):Word→Word:=dropBy sdHead3590 (traceQueryPayload3590 g)
def traceQueryBit3590 (g:Word→Word):Word→Bool:=
  eqW (takeBy (fun _=>[true]) (traceQuerySuffix3590 g)) (fun _=>[true])

theorem traceQueryBit_rep3590 (g:Word→Word)(hg:WRep g):BRep (traceQueryBit3590 g):=
  eqW_rep _ _
    (takeBy_rep _ _ (ProducerBasic.const_rep _)
      (dropBy_rep _ _ sdHead_rep3590 (wordComp g nativeFields3590 hg nativeFields_rep3590)))
    (ProducerBasic.const_rep _)

theorem traceQueryBit_exact3590 (g:Word→Word)(J E F T:Nat)
    (hj:J.size<(g (payTuple3582 E F T)).length):
    traceQueryBit3590 g (sdInput3590 J E F T)=true↔
      rawBit J.size (g (payTuple3582 E F T)):=by
  let w:=sdInput3590 J E F T
  let Z:=g (payTuple3582 E F T)
  change J.size<Z.length at hj
  obtain ⟨hh,hf⟩:=sd_fields_exact3590 J E F T
  have hpay:traceQueryPayload3590 g w=Z:=congrArg g hf
  have hhead:(sdHead3590 w).length=J.size:=by rw [hh,Nat.size_eq_bits_len]
  have hdrop:traceQuerySuffix3590 g w=Z.drop J.size:=by
    unfold traceQuerySuffix3590
    rw [dropBy_exact _ _ _ (by rw [hhead,hpay];exact hj.le),hhead,hpay]
  unfold traceQueryBit3590
  rw [eqW_exact]
  rw [takeBy_exact _ _ _ (by rw [hdrop,List.length_drop];simp only [List.length_cons,List.length_nil];omega),hdrop]
  change (Z.drop J.size).take 1=[true]↔rawBit J.size Z
  have hpos:0<(Z.drop J.size).length:=by rw [List.length_drop];omega
  cases hd:Z.drop J.size with
  | nil=>simp [hd] at hpos
  | cons b rest=>
    have he:=congrArg (fun v:List Bool=>v[0]?.getD false) hd
    have hb:Z[J.size]?.getD false=b:=by simpa [List.getElem?_drop] using he
    unfold rawBit
    rw [hb]
    cases b <;> simp

-- This is the existing native runner conversion, specialized to our
-- actual query. Avoid the large historical strict-SD/formed-realizer
-- import chain entirely.
theorem bRep_inP3590 {f:Word→Bool}(hf:BRep f):inP (fun w=>f w=true):=by
  obtain ⟨r,hr⟩:=hf
  obtain ⟨E,C,d,hd,hp,hT⟩:=total_decision_of_routine r
  apply PaperI.ConventionalInit.total_native_runner_inP _ E C d hd hp
  intro F
  obtain ⟨t,cs,ht,hfirst,hfinal⟩:=hT F
  exact ⟨t,cs,f F,ht,hfirst,by rwa [hr F] at hfinal,Iff.rfl⟩

theorem traceQuery_inP3590 (g:Word→Word)(hg:WRep g):inP (fun w=>traceQueryBit3590 g w=true):=
  bRep_inP3590 (traceQueryBit_rep3590 g hg)

#print axioms sd_fields_exact3590
#print axioms traceQueryBit_rep3590
#print axioms traceQueryBit_exact3590
#print axioms bRep_inP3590
#print axioms traceQuery_inP3590
end
end G3510
