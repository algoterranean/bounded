import PaperIIControllerLiteralFrame1067
import PaperIIControllerNormalizeTable1067
import PaperIIPCMRawFrameRegenerate
import PaperIIControllerStageNative

/-! Actual variable negative descriptor compiler: the single fixed
ordinary R source is opaque and constant in the output program.
Only its literal ordinal/coordinate prefixWord and regenerated witness
normalization are variable. Native branch linkage is serialized
exactly, without running any generator or checker. -/
set_option maxHeartbeats 650000
set_option maxRecDepth 6000
namespace ATG.PaperII.ControllerNegativeSerialize1067
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMWordCompFull ConePack Loader Comparator
open ControllerWordOps PCMTraceDims
open CanonicalClockNative (U)
open PCMRawFrameChain PCMRawFrameComplete PCMRawFrameSeedPath
open SourceVirtualInput (Search)
open SourceModel

def input (r m:Nat):Word:=encode [U r,U m]
def frameU (f:WF):WF:=plus (unaryOf f) (plus (fun _=>[false]) f)
-- the constant false-field is one bit, not an omitted delimiter
theorem frameU_rep_exact (f:WF)(hf:WRep f):WRep (frameU f):=
  plus_rep _ _ (unaryOf_rep _ hf) (plus_rep _ _ (ProducerBasic.const_rep [false]) hf)
def prefixWord:WF:=plus (frameU (nth 0)) (frameU (nth 1))
theorem prefix_rep:WRep prefixWord:=plus_rep _ _ (frameU_rep_exact _ (nth_rep 0)) (frameU_rep_exact _ (nth_rep 1))
theorem prefix_exact (r m:Nat):prefixWord (input r m)=staticPrefix r m:=by
  let w:=input r m
  have h0:nth 0 w=U r:=nth_encode _ _ (by simp)
  have h1:nth 1 w=U m:=nth_encode _ _ (by simp)
  change prefixWord w=_
  unfold prefixWord frameU plus unaryOf staticPrefix PCMRawFrameExternal.frame
  rw [h0,h1]
  simp only [U,List.append_assoc]

def prefixCode (w:Word):Word:=ControllerLiteralFrame1067.serialize (prefixWord w)
theorem prefixCode_rep:WRep prefixCode:=wordComp ControllerLiteralFrame1067.serialize prefixWord
  ControllerLiteralFrame1067.serialize_rep prefix_rep
theorem prefixCode_exact (r m:Nat):
    prefixCode (input r m)=markedCode .decision (PCMDecisionFull.code (PCMRawFrameLiteral.spec (staticPrefix r m))):=by
  rw [prefixCode,prefix_exact,ControllerLiteralFrame1067.serialize_exact]

theorem link_legal (As:List Code)(D:Code)(h:∀ A∈As,Legal .decision A)(hd:Legal .decision D):
    Legal .decision (PCMRawFrameChain.link As D):=by
  induction As with
  | nil=>exact hd
  | cons A As ih=>
    change Legal .decision (branchCode A (link As D) 0 0)
    exact FiniteList.branch_legal_wide _ _ _ _ (h A (by simp))
      (ih (fun C hC=>h C (by simp [hC]))) (Nat.zero_le _) (Nat.zero_le _)

def tailSegments:List Code:=[
  PCMDecisionFull.code PCMRawFrameExternal.spec,
  PCMDecisionFull.code PCMRawFrameCertHeader.spec,
  PCMDecisionFull.code PCMRawFrameCertCopy.spec,
  PCMDecisionFull.code PCMRawFrameOrigins.rewindAB,
  PCMDecisionFull.code (PCMRawFrameLiteral.spec suffix),
  PCMDecisionFull.code PCMRawFrameTally.seedSpec]
theorem tailSegments_legal:∀ A∈tailSegments,Legal .decision A:=by
  intro A h
  simp only [tailSegments,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> exact PCMDecisionFull.code_legal _
def fixedTail (P:Search):Code:=
  link tailSegments (PCMDecisionFull.code (PCMRawFrameTallyRun.spec P))
theorem fixedTail_legal (P:Search):Legal .decision (fixedTail P):=
  link_legal _ _ tailSegments_legal (PCMDecisionFull.code_legal _)

def join (f g:WF):WF:=ControllerStageNative.link f g (num 0) (num 0)
theorem join_rep (f g:WF)(hf:WRep f)(hg:WRep g):WRep (join f g):=
  ControllerStageNative.link_rep _ _ _ _ hf hg (num_rep _) (num_rep _)
theorem join_exact (f g:WF)(w:Word)(C D:Code)
    (hf:f w=markedCode .decision C)(hg:g w=markedCode .decision D)
    (hc:Legal .decision C)(hd:Legal .decision D):
    join f g w=markedCode .decision (branchCode C D 0 0):=
  ControllerStageNative.link_exact hf hg rfl rfl hc hd (by omega) (by omega)
def midCode (P:Search):WF:=join prefixCode (ControllerStageNative.literal (fixedTail P))
theorem midCode_rep (P:Search):WRep (midCode P):=
  join_rep _ _ prefixCode_rep (ControllerStageNative.literal_rep _)
def adapterCode (P:Search):WF:=join (ControllerStageNative.literal (PCMDecisionFull.code PCMRawFrameOrigins.startSpec)) (midCode P)
theorem adapterCode_rep (P:Search):WRep (adapterCode P):=
  join_rep _ _ (ControllerStageNative.literal_rep _) (midCode_rep P)
theorem seed_legal (P:Search)(r m:Nat):Legal .decision (PCMRawFrameAdapter.adapter P r m):=by
  unfold PCMRawFrameAdapter.adapter
  apply link_legal
  · intro A h
    simp only [seedSegments,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact PCMDecisionFull.code_legal _
  · exact PCMDecisionFull.code_legal _
theorem adapterCode_exact (P:Search)(r m:Nat):
    adapterCode P (input r m)=markedCode .decision (PCMRawFrameAdapter.adapter P r m):=by
  have hm:midCode P (input r m)=markedCode .decision
      (branchCode (PCMDecisionFull.code (PCMRawFrameLiteral.spec (staticPrefix r m))) (fixedTail P) 0 0):=
    join_exact _ _ _ _ _ (prefixCode_exact r m) rfl (PCMDecisionFull.code_legal _) (fixedTail_legal P)
  have h:=join_exact (ControllerStageNative.literal (PCMDecisionFull.code PCMRawFrameOrigins.startSpec))
    (midCode P) (input r m) _ _ rfl hm (PCMDecisionFull.code_legal _)
    (FiniteList.branch_legal_wide _ _ _ _ (PCMDecisionFull.code_legal _) (fixedTail_legal P) (Nat.zero_le _) (Nat.zero_le _))
  exact h

def cleanCode (P:Search):WF:=ControllerStageNative.link (adapterCode P)
  (ControllerStageNative.literal PCMRawFrameCleanupPath.cleaner)
  (num PCMRawFrameCleanupPath.cleaner.q) (num 0)
theorem cleanCode_rep (P:Search):WRep (cleanCode P):=
  ControllerStageNative.link_rep _ _ _ _ (adapterCode_rep P) (ControllerStageNative.literal_rep _) (num_rep _) (num_rep _)
theorem cleaner_legal:Legal .decision PCMRawFrameCleanupPath.cleaner:=by
  unfold PCMRawFrameCleanupPath.cleaner
  apply link_legal
  · intro A h
    simp only [PCMRawFrameCleanupPath.fragments,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl <;> exact PCMDecisionFull.code_legal _
  · exact PCMDecisionFull.code_legal _
theorem cleanCode_exact (P:Search)(r m:Nat):
    cleanCode P (input r m)=markedCode .decision (PCMRawFrameCleanAdapter.cleanAdapter P r m):=
  ControllerStageNative.link_exact (adapterCode_exact P r m) rfl rfl rfl (seed_legal P r m) cleaner_legal (by omega) (by omega)

def negativeInput (H:Routine)(x:Word)(r:Nat):Word:=encode [markedCode .search H.code,x,U r]
def generatorArg:WF:=packFields [nth 0,nth 1]
theorem generatorArg_rep:WRep generatorArg:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl <;> exact nth_rep _
def adapterArg:WF:=packFields [nth 2,unaryOf (nth 1)]
theorem adapterArg_rep:WRep adapterArg:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact nth_rep _
  · exact unaryOf_rep _ (nth_rep 1)
def generator (w:Word):Word:=ControllerNormalizeTable1067.serialize (generatorArg w)
theorem generator_rep:WRep generator:=wordComp ControllerNormalizeTable1067.serialize generatorArg
  ControllerNormalizeTable1067.serialize_rep generatorArg_rep
def clean (P:Search)(w:Word):Word:=cleanCode P (adapterArg w)
theorem clean_rep (P:Search):WRep (clean P):=wordComp (cleanCode P) adapterArg (cleanCode_rep P) adapterArg_rep
def negative (P:Search):WF:=join generator (clean P)
theorem negative_rep (P:Search):WRep (negative P):=join_rep _ _ generator_rep (clean_rep P)

theorem negative_exact (P:Search)(r:Nat)(H:Routine)(x:Word):
    negative P (negativeInput H x r)=markedCode .decision (PCMRawFrameRegenerate.negativeCode P r H x):=by
  let w:=negativeInput H x r
  have h0:nth 0 w=markedCode .search H.code:=nth_encode _ _ (by simp)
  have h1:nth 1 w=x:=nth_encode _ _ (by simp)
  have h2:nth 2 w=U r:=nth_encode _ _ (by simp)
  have hG:generatorArg w=ControllerNormalizeAddress1067.ctx H.code x:=by
    change encode [nth 0 w,nth 1 w]=_
    rw [h0,h1];rfl
  have hA:adapterArg w=input r x.length:=by
    change encode [nth 2 w,unaryOf (nth 1) w]=_
    rw [h2,unaryOf,h1];rfl
  have hg:generator w=markedCode .decision (NormalizedSearch.code H.code x):=by
    rw [generator,hG,ControllerNormalizeTable1067.serialize_exact _ _ H.legal]
  have hn:clean P w=markedCode .decision (PCMRawFrameCleanAdapter.cleanAdapter P r x.length):=by
    rw [clean,hA,cleanCode_exact]
  have hL:Legal .decision (PCMRawFrameCleanAdapter.cleanAdapter P r x.length):=
    FiniteList.branch_legal_wide _ _ _ _ (seed_legal P r x.length) cleaner_legal (by omega) (Nat.zero_le _)
  exact join_exact _ _ _ _ _ hg hn (NormalizedSearch.code_legal _ _ H.legal) hL

#print axioms prefix_rep
#print axioms prefix_exact
#print axioms prefixCode_exact
#print axioms link_legal
#print axioms adapterCode_rep
#print axioms seed_legal
#print axioms adapterCode_exact
#print axioms cleaner_legal
#print axioms cleanCode_exact
#print axioms negative_rep
#print axioms negative_exact
end ATG.PaperII.ControllerNegativeSerialize1067
