import PaperIISourceOldBounded1069
import PaperIIDynamicTraceAssemblyExact
import PaperIISourceUnaryClosure
import PaperIIControllerRelocateBlock
import PaperIIControllerWordOps
import PaperIIControllerPreCompose1068
import PaperIIFormedValidName

/-! Exact old-language native code validity in the actual represented
source reduct. Its extra rank prefix is constructed by the existing
actual native rank-stream program, not by arbitrary witness choice. -/
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceOrdinaryValid1070
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.LiteralFormulaCoord
open ATG.PaperII.OldBoundedCompiler ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.ActualOldLanguageReduct1068 ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.SourceNativeClosure ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.TypedNativeTotal
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVSchemes
open ATG.TwoSorted
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.ActualDecisionSyntax
open PCMKernelClosure PCMWordCompFull PCMRecordCompose
abbrev Bits:=PaperI.Native.Bits
noncomputable section

abbrev VC:=prepend (prepend (fun _:Fin 2=>Ty.str))
def binding:Binding VC where
  num i:=.sizeVar (if i=0 then 0 else 1)
  str i:=if i=0 then 2 else 3
  strType i:=by by_cases h:i=0 <;> simp only [h,if_true,if_false] <;> rfl

def env (U:Large Bits)(g:Nat→Routine)(q b:TRep U g .num)(E R:TRep U g .str):REnv U g VC:=
  rpush .num q (rpush .num b (![E,R]:REnv U g (fun _:Fin 2=>Ty.str)))

theorem static_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)
    (q b:TRep U g .num)(E R:TRep U g .str):
    Eval (oldModel U g cl) (fun i=>if i=0 then qrep q.1 q.2 else qrep b.1 b.2)
      (fun i=>if i=0 then qrep E.1 E.2 else qrep R.1 R.2) (staticFormula .decision)↔
    U.mem (fun x=>Eval listModel (bodyEnv (q.1 x) (b.1 x))
      (fun i=>if i=0 then (E.1 x).val else (R.1 x).val) (staticFormula .decision)):=by
  let r:=env U g q b E R
  have hn:numEnv U g cl binding r=fun i=>if i=0 then qrep q.1 q.2 else qrep b.1 b.2:=by
    funext i
    by_cases h:i=0
    · subst i;rfl
    · rw [if_neg h]
      apply (LiteralVPVSourceHull.qrep_eq _ _ _ _).mpr
      apply U.mono _ U.whole
      intro x _
      change oldNum binding (fun j=>(r j).1 x) i=b.1 x
      unfold oldNum
      rw [show binding.num i=.sizeVar 1 by simp [binding,h]]
      rfl
  have hs:strEnv U g cl binding r=fun i=>if i=0 then qrep E.1 E.2 else qrep R.1 R.2:=by
    funext i
    by_cases h:i=0
    · subst i;rfl
    · rw [if_neg h]
      apply (LiteralVPVSourceHull.qrep_eq _ _ _ _).mpr
      apply U.mono _ U.whole
      intro x _
      change stringVal binding (fun j=>(r j).1 x) i=R.1 x
      rw [FormedTerminalNames.stringVal_at binding _ i 3 (by simp [binding,h]) rfl]
      rfl
  have heN (x:Bits):oldNum binding (fun j=>(r j).1 x)=bodyEnv (q.1 x) (b.1 x):=by
    funext i
    by_cases h:i=0
    · subst i;rfl
    · unfold oldNum bodyEnv
      rw [show binding.num i=.sizeVar 1 by simp [binding,h],if_neg h]
      rfl
  have heS (x:Bits):oldStr binding (fun j=>(r j).1 x)=fun i=>if i=0 then (E.1 x).val else (R.1 x).val:=by
    funext i
    by_cases h:i=0
    · subst i;rfl
    · unfold oldStr
      rw [FormedTerminalNames.stringVal_at binding _ i 3 (by simp [binding,h]) rfl,if_neg h]
      rfl
  rw [←hn,←hs]
  refine (old_bounded_coord U g cl (staticFormula .decision) binding r).trans ?_
  constructor <;> intro h <;> apply U.mono _ h <;> intro x hx
  · simpa only [heN,heS] using hx
  · simpa only [heN,heS] using hx

def qRep (U:Large Bits)(g:Nat→Routine)(hg:Covers g)(E:TRep U g .str):TRep U g .num:=
  ⟨fun x=>(PCMCodeShape.qWord (E.1 x).val).length,
    SourceUnaryClosure.length_rep U g hg _ (wrep_closed U g hg PCMCodeShape.qWord PCMCodeShape.qWord_rep _ E.2)⟩
def widthNative:Word→Word:=ControllerWordOps.widthOf PCMCodeShape.qWord
theorem widthNative_rep:WRep widthNative:=ControllerWordOps.widthOf_rep _ PCMCodeShape.qWord_rep
def bRep (U:Large Bits)(g:Nat→Routine)(hg:Covers g)(E:TRep U g .str):TRep U g .num:=
  ⟨fun x=>(widthNative (E.1 x).val).length,
    SourceUnaryClosure.length_rep U g hg _ (wrep_closed U g hg _ widthNative_rep _ E.2)⟩

def rankArgs:Word→Word:=packFields [id,fun _=>[],fun _=>[]]
theorem rankArgs_rep:WRep rankArgs:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact PCMIdentity.identity_rep
  · exact ProducerBasic.const_rep _
  · exact ProducerBasic.const_rep _
def rankNative (w:Word):Word:=mark (DynamicTraceAssembly.rankStream (rankArgs w))
theorem rankNative_rep:WRep rankNative:=wordComp mark _ PCMMarker.marker_rep
  (wordComp _ _ DynamicTraceAssembly.rankStream_rep rankArgs_rep)
def RRep (U:Large Bits)(g:Nat→Routine)(hg:Covers g)(E:TRep U g .str):TRep U g .str:=
  ⟨fun x=>markedStr (DynamicTraceAssembly.rankStream (rankArgs (E.1 x).val)),
    wrep_closed U g hg _ rankNative_rep _ E.2⟩

theorem represented_rank_exact (U:Large Bits)(g:Nat→Routine)(hg:Covers g)(E:TRep U g .str)
    (x:Bits)(C:Code)(h:parseMarked .decision (E.1 x).val=some C):
    (qRep U g hg E).1 x=C.q ∧ (bRep U g hg E).1 x=width C.q ∧
      rankPrefix C.q (width C.q) ((RRep U g hg E).1 x).val=some (rankRows C.q):=by
  have hc:=FairProducer.parsed_legal _ _ h
  have he:=ControllerPreCompose1068.parsed_exact .decision _ _ h
  have hq:PCMCodeShape.qWord (E.1 x).val=CanonicalClockNative.U C.q:=by
    rw [he,ControllerRelocateBlock.qWord_exact _ hc]
  have hq':(qRep U g hg E).1 x=C.q:=by simp [qRep,hq,CanonicalClockNative.U]
  have hb:(bRep U g hg E).1 x=width C.q:=by
    change (ControllerWordOps.widthOf PCMCodeShape.qWord (E.1 x).val).length=_
    rw [ControllerWordOps.widthOf_len,hq];simp [CanonicalClockNative.U]
  have ha:rankArgs (E.1 x).val=DynamicTraceAssembly.input C [] 0:=by
    rw [he];rfl
  have hr:DynamicTraceAssembly.rankStream (rankArgs (E.1 x).val)=(rankRows C.q).flatten:=by
    rw [ha,DynamicTraceAssembly.rankStream_exact _ _ _ hc]
  have hw:rankWord C.q (width C.q) (rankRows C.q)=(rankRows C.q).flatten:=by
    unfold rankWord
    rw [PCMCodecTotal.list_concat _ _ _ (by simp [rankRows])]
    simp [bitsCodec]
  have hl:(rankWord C.q (width C.q) (rankRows C.q)).length=(C.q+2)*width C.q:=by
    unfold rankWord
    rw [(listCodec _ _).encode_size _ (rankWord_good (rankRows_ok C.q)),listCodec_size]
    rfl
  refine ⟨hq',hb,?_⟩
  change rankPrefix C.q (width C.q) (mark (DynamicTraceAssembly.rankStream (rankArgs (E.1 x).val)))=_
  rw [hr,←hw]
  unfold rankPrefix mark
  rw [←hl,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  exact ((listCodec _ _).exact_decode _ _).mpr ⟨rankWord_good (rankRows_ok C.q),rfl⟩

theorem old_valid_coord (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(hg:Covers g)
    (E:TRep U g .str):
    ValidDecCodeI (oldModel U g cl) (qrep E.1 E.2)↔U.mem (fun x=>valid (E.1 x)):=by
  constructor
  · rintro ⟨q,b,R,h⟩
    rw [←chooseRep_eq q,←chooseRep_eq b,←chooseRep_eq R] at h
    have h' := (static_coord U g cl (chooseRep q) (chooseRep b) E (chooseRep R)).mp h
    apply U.mono _ h'
    intro x hx
    obtain ⟨C,rows,hC,_,_,_⟩:=(staticFormula_exact .decision _ _ _ _).mp hx
    exact ⟨C,hC⟩
  · intro h
    let q:=qRep U g hg E
    let b:=bRep U g hg E
    let R:=RRep U g hg E
    refine ⟨qrep q.1 q.2,qrep b.1 b.2,qrep R.1 R.2,(static_coord U g cl q b E R).mpr ?_⟩
    apply U.mono _ h
    intro x hx
    obtain ⟨C,hC⟩:=hx
    obtain ⟨hq,hb,hR⟩:=represented_rank_exact U g hg E x C hC
    change Eval listModel (bodyEnv (q.1 x) (b.1 x)) _ _
    change q.1 x=C.q at hq
    change b.1 x=width C.q at hb
    rw [hq,hb]
    exact (staticFormula_exact .decision _ _ _ _).mpr ⟨C,rankRows C.q,hC,rfl,hR,rankRows_ok C.q⟩

#print axioms static_coord
#print axioms widthNative_rep
#print axioms rankNative_rep
#print axioms represented_rank_exact
#print axioms old_valid_coord
end
end ATG.PaperII.SourceOrdinaryValid1070
