import PaperIIControllerBranchNative
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerStageNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open CanonicalClockNative (U)
open ConePack Loader Comparator KeyMove FiniteList DynamicStages
noncomputable section

def link (f g y n:Word→Word):Word→Word:=fun w=>ControllerBranchNative.serialize (packFields [f,g,y,n] w)
theorem link_rep (f g y n:Word→Word) (hf:WRep f) (hg:WRep g) (hy:WRep y) (hn:WRep n):WRep (link f g y n):=by
  have h:WRep (packFields [f,g,y,n]):=by
    apply packFields_rep
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl|rfl <;> assumption
  exact wordComp ControllerBranchNative.serialize (packFields [f,g,y,n]) ControllerBranchNative.serialize_rep h

theorem link_exact {f g y n:Word→Word} {w:Word} {C D:Code} {a b:Nat}
    (hC:f w=markedCode .decision C) (hD:g w=markedCode .decision D)
    (hA:y w=U a) (hB:n w=U b)
    (hc:Legal .decision C) (hd:Legal .decision D) (ha:a≤D.q+1) (hb:b≤D.q+1):
    link f g y n w=markedCode .decision (branchCode C D a b):=by
  unfold link packFields
  simp only [List.map_cons,List.map_nil,hC,hD,hA,hB]
  exact ControllerBranchNative.serialize_exact _ _ _ _ hc hd ha hb

def num (a:Nat):Word→Word:=fun _=>U a
theorem num_rep (a:Nat):WRep (num a):=ProducerBasic.const_rep _
def literal (C:Code):Word→Word:=fun _=>markedCode .decision C
theorem literal_rep (C:Code):WRep (literal C):=ProducerBasic.const_rep _
def qOf (f:Word→Word):Word→Word:=fun w=>PCMCodeShape.qWord (f w)
theorem qOf_rep (f:Word→Word) (hf:WRep f):WRep (qOf f):=
  wordComp PCMCodeShape.qWord f PCMCodeShape.qWord_rep hf
def add (f g:Word→Word):Word→Word:=fun w=>f w++g w
theorem add_rep (f g:Word→Word) (hf:WRep f) (hg:WRep g):WRep (add f g):=
  ProducerClockFields.append_rep f g hf hg

def clean (d:Word→Word):Word→Word:=link (literal resetCode) (link (literal moveCode) d (num 0) (num 0)) (num 0) (num 0)
theorem clean_rep (d:Word→Word) (hd:WRep d):WRep (clean d):=
  link_rep _ _ _ _ (literal_rep _) (link_rep _ _ _ _ (literal_rep _) hd (num_rep _) (num_rep _)) (num_rep _) (num_rep _)

theorem clean_exact {d:Word→Word} {w:Word} {D:Code} (h:d w=markedCode .decision D) (hd:Legal .decision D):
    clean d w=markedCode .decision (cleanThen D):=by
  have hE:link (literal moveCode) d (num 0) (num 0) w=markedCode .decision (eraseThen D):=
    link_exact rfl h rfl rfl moveCode_legal hd (by omega) (by omega)
  exact link_exact rfl hE rfl rfl resetCode_legal (eraseThen_legal D hd) (by omega) (by omega)

def cleanup (d e:Word→Word):Word→Word:=
  link (literal moveCode) (link (literal moveCode) d e e) (num 0) (num 0)
theorem cleanup_rep (d e:Word→Word) (hd:WRep d) (he:WRep e):WRep (cleanup d e):=
  link_rep _ _ _ _ (literal_rep _) (link_rep _ _ _ _ (literal_rep _) hd he he) (num_rep _) (num_rep _)
theorem cleanup_exact {d e:Word→Word} {w:Word} {D:Code} {entry:Nat}
    (h:d w=markedCode .decision D) (he:e w=U entry) (hd:Legal .decision D) (hentry:entry≤D.q+1):
    cleanup d e w=markedCode .decision (cleanupThenAt D entry):=by
  have hE:=link_exact (f:=literal moveCode) (g:=d) (y:=e) (n:=e)
    rfl h he he moveCode_legal hd hentry hentry
  exact link_exact rfl hE rfl rfl moveCode_legal
    (branch_legal_wide moveCode D entry entry moveCode_legal hd hentry hentry) (by omega) (by omega)

def gBlock (g:Word→Word):Word→Word:=link g (literal moveCompareCode) (num 0) (num 0)
theorem gBlock_rep (g:Word→Word) (hg:WRep g):WRep (gBlock g):=
  link_rep _ _ _ _ hg (literal_rep _) (num_rep _) (num_rep _)
theorem gBlock_exact {g:Word→Word} {w:Word} {G:Code} (h:g w=markedCode .decision G) (hg:Legal .decision G):
    gBlock g w=markedCode .decision (generatedComposite G):=
  link_exact h rfl rfl rfl hg (by exact moveCompare_legal) (by omega) (by omega)

def rFail (d:Word→Word):Word→Word:=cleanup (clean d) (num 4)
theorem rFail_rep (d:Word→Word) (hd:WRep d):WRep (rFail d):=cleanup_rep _ _ (clean_rep _ hd) (num_rep _)
theorem rFail_exact {d:Word→Word} {w:Word} {D:Code} (h:d w=markedCode .decision D) (hd:Legal .decision D):
    rFail d w=markedCode .decision (rFailure D):=by
  exact cleanup_exact (clean_exact h hd) rfl (cleanThen_legal D hd) (by change 4≤(missTail D).q+1;rw [missTail_q];omega)

def rLink (r d:Word→Word):Word→Word:=link r (rFail d) (add (qOf (rFail d)) (num 1)) (num 0)
theorem rLink_rep (r d:Word→Word) (hr:WRep r) (hd:WRep d):WRep (rLink r d):=by
  have h:=rFail_rep _ hd
  exact link_rep _ _ _ _ hr h (add_rep _ _ (qOf_rep _ h) (num_rep _)) (num_rep _)
theorem rLink_exact {r d:Word→Word} {w:Word} {R D:Code}
    (hR:r w=markedCode .decision R) (hD:d w=markedCode .decision D)
    (hr:Legal .decision R) (hd:Legal .decision D):
    rLink r d w=markedCode .decision (rBlock R D):=by
  have hF:=rFail_exact hD hd
  have hq:add (qOf (rFail d)) (num 1) w=U ((rFailure D).q+1):=by
    unfold add qOf num
    rw [hF,ControllerRelocateBlock.qWord_exact _ (rFailure_legal D hd)]
    exact (List.replicate_add _ _ _).symm
  exact link_exact hR hF hq rfl hr (rFailure_legal D hd) (by omega) (by omega)

def pFail (r d:Word→Word):Word→Word:=cleanup (rLink r d) (num 0)
theorem pFail_rep (r d:Word→Word) (hr:WRep r) (hd:WRep d):WRep (pFail r d):=
  cleanup_rep _ _ (rLink_rep _ _ hr hd) (num_rep _)
theorem pFail_exact {r d:Word→Word} {w:Word} {R D:Code}
    (hR:r w=markedCode .decision R) (hD:d w=markedCode .decision D)
    (hr:Legal .decision R) (hd:Legal .decision D):
    pFail r d w=markedCode .decision (pFailure R D):=
  cleanup_exact (rLink_exact hR hD hr hd) rfl (rBlock_legal _ _ hr hd) (by omega)

def pLink (p r d:Word→Word):Word→Word:=link p (pFail r d) (qOf (pFail r d)) (num 0)
theorem pLink_rep (p r d:Word→Word) (hp:WRep p) (hr:WRep r) (hd:WRep d):WRep (pLink p r d):=by
  have h:=pFail_rep _ _ hr hd
  exact link_rep _ _ _ _ hp h (qOf_rep _ h) (num_rep _)
theorem pLink_exact {p r d:Word→Word} {w:Word} {P R D:Code}
    (hP:p w=markedCode .decision P) (hR:r w=markedCode .decision R) (hD:d w=markedCode .decision D)
    (hp:Legal .decision P) (hr:Legal .decision R) (hd:Legal .decision D):
    pLink p r d w=markedCode .decision (pBlock P R D):=by
  have hF:=pFail_exact hR hD hr hd
  have hq:qOf (pFail r d) w=U (pFailure R D).q:=by
    rw [qOf,hF,ControllerRelocateBlock.qWord_exact _ (pFailure_legal _ _ hr hd)]
  exact link_exact hP hF hq rfl hp (pFailure_legal _ _ hr hd) (by omega) (by omega)

def stage (g p r d:Word→Word):Word→Word:=
  link (gBlock g) (clean (pLink p r d)) (num 0) (add (add (num 16) (qOf p)) (qOf r))
theorem stage_rep (g p r d:Word→Word) (hg:WRep g) (hp:WRep p) (hr:WRep r) (hd:WRep d):WRep (stage g p r d):=
  link_rep _ _ _ _ (gBlock_rep _ hg) (clean_rep _ (pLink_rep _ _ _ hp hr hd)) (num_rep _)
    (add_rep _ _ (add_rep _ _ (num_rep _) (qOf_rep _ hp)) (qOf_rep _ hr))

theorem stage_exact {g p r d:Word→Word} {w:Word} {G P R D:Code}
    (hG:g w=markedCode .decision G) (hP:p w=markedCode .decision P)
    (hR:r w=markedCode .decision R) (hD:d w=markedCode .decision D)
    (hg:Legal .decision G) (hp:Legal .decision P) (hr:Legal .decision R) (hd:Legal .decision D):
    stage g p r d w=markedCode .decision (dynamicStage G P R D):=by
  have hN:add (add (num 16) (qOf p)) (qOf r) w=U (missOffset P R):=by
    unfold add num qOf
    rw [hP,hR,ControllerRelocateBlock.qWord_exact _ hp,ControllerRelocateBlock.qWord_exact _ hr]
    simp only [U,List.replicate_append_replicate]
    congr 1
    unfold missOffset
    omega
  have hL:Legal .decision (pBlock P R D):=pBlock_legal _ _ _ hp hr hd
  have hM:missOffset P R≤(matchBlock P R D).q+1:=by rw [matchBlock_q];omega
  exact link_exact (gBlock_exact hG hg) (clean_exact (pLink_exact hP hR hD hp hr hd) hL) rfl hN
    (generatedComposite_legal _ hg) (matchBlock_legal _ _ _ hp hr hd) (by omega) hM

def stageInput (G P R D:Code):Word:=encode [markedCode .decision G,markedCode .decision P,
  markedCode .decision R,markedCode .decision D]
def emit : Word→Word:=stage (nth 0) (nth 1) (nth 2) (nth 3)
theorem emit_rep:WRep emit:=stage_rep _ _ _ _ (nth_rep _) (nth_rep _) (nth_rep _) (nth_rep _)
theorem emit_exact (G P R D:Code) (hg:Legal .decision G) (hp:Legal .decision P)
    (hr:Legal .decision R) (hd:Legal .decision D):
    emit (stageInput G P R D)=markedCode .decision (dynamicStage G P R D):=
  stage_exact (nth_encode _ _ (by simp)) (nth_encode _ _ (by simp))
    (nth_encode _ _ (by simp)) (nth_encode _ _ (by simp)) hg hp hr hd

#print axioms link_rep
#print axioms link_exact
#print axioms clean_rep
#print axioms clean_exact
#print axioms cleanup_rep
#print axioms cleanup_exact
#print axioms gBlock_exact
#print axioms rFail_exact
#print axioms rLink_exact
#print axioms pFail_exact
#print axioms pLink_exact
#print axioms stage_rep
#print axioms stage_exact
#print axioms emit_rep
#print axioms emit_exact
end
end ATG.PaperII.ControllerStageNative
