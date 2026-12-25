import PaperIIPCMRawFrameOrigins
import PaperIIDynamicStages
set_option maxHeartbeats 400000
namespace ATG.PaperII.PCMRawFrameChain
open PaperI.Native Loader Comparator FiniteList
open PCMCutoff (iter iter_add iter_chain)

theorem frozen_iter (C:Code)(F:Word)(z:Config)(hz:C.q≤z.state)(t:Nat):
    iter (step .decision (some C) F) z t=z:=by
  induction t with
  | zero=>rfl
  | succ t ih=>rw [iter,ih,terminal_frozen hz]

/-- A supplied actual terminal trajectory can be cropped at its real
first terminal row; no fake pre-terminal checks are appended. -/
theorem first_run (C:Code)(F:Word)(c z:Config)(t:Nat)
    (hc:c.state<C.q)(he:iter (step .decision (some C) F) c t=z)(hz:C.q≤z.state):
    ∃ u,0<u ∧ u≤t ∧ Runs C F c u z:=by
  let p:Nat→Prop:=fun j=>C.q≤(iter (step .decision (some C) F) c j).state
  have hex:∃ j,p j:=⟨t,by simpa [p,he] using hz⟩
  let u:=Nat.find hex
  have hu:u≤t:=Nat.find_min' hex (by simpa [p,he] using hz)
  have ht:p u:=Nat.find_spec hex
  have hp:0<u:=by
    by_contra hh
    have h0:u=0:=by omega
    have h:=ht
    rw [h0] at h
    exact (Nat.not_le_of_gt hc) h
  let w:=iter (step .decision (some C) F) c u
  have hw:w=z:=by
    rw [←he,show t=u+(t-u) by omega,iter_add]
    exact (frozen_iter C F w ht (t-u)).symm
  refine ⟨u,hp,hu,?_,?_⟩
  · exact (iter_chain _ _ _).symm.trans hw
  · intro j hj
    unfold tr
    rw [makeChain_getD_at _ _ _ _ _ (by omega),←iter_chain]
    exact Nat.lt_of_not_ge (Nat.find_min hex hj)

/-- Finite sequence of actual native accepting fragments, with all
intermediate physical configurations retained (only control reset). -/
inductive Path (F:Word): List Code→Config→Config→Nat→Prop
  | nil (c:Config): Path F [] c c 0
  | cons (A:Code)(As:List Code)(c z f:Config)(t u:Nat)
      (legal:Legal .decision A)(entry:c.state<A.q)
      (run:iter (step .decision (some A) F) c t=z)(accept:z.state=A.q)
      (tail:Path F As {z with state:=0} f u):Path F (A::As) c f (t+u)

def link (As:List Code)(D:Code):Code:=As.foldr (fun A B=>branchCode A B 0 0) D
def width (As:List Code):Nat:=(As.map Code.q).sum

theorem link_q (As:List Code)(D:Code):(link As D).q=width As+D.q:=by
  induction As with
  | nil=>simp [link,width]
  | cons A As ih=>
    change A.q+(link As D).q=A.q+width As+D.q
    rw [ih,Nat.add_assoc]

theorem linked (F:Word)(D:Code)(hD:Legal .decision D)
    (As:List Code)(c f:Config)(v:Nat)(h:Path F As c f v)
    (T i:Nat)(hi:Inv .decision (some (link As D)) F T i c)
    {z:Config}{u:Nat}(hr:Runs D F f u z):
    Legal .decision (link As D) ∧
      ∃ t,t≤v+u ∧ Runs (link As D) F c t (shiftConfig (width As) z):=by
  induction h generalizing i with
  | nil c=>
    exact ⟨hD,u,by simp,by simpa [link,width,shiftConfig] using hr⟩
  | cons A As c mid f t v ha he ht hm tail ih=>
    let B:=link As D
    obtain ⟨s,hsp,hsv,hs⟩:=first_run A F c mid t he ht (by omega)
    have hiA:Inv .decision (some A) F T i c:=by
      have hv:=inv_replace_state _ A F T i c.state c hi (by omega)
      cases c;exact hv
    have hmid:=run_inv A F c mid T i s ha hiA hs
    have hiB:Inv .decision (some B) F T (i+s) {mid with state:=0}:=
      inv_replace_state A B F T _ 0 mid hmid (Nat.zero_le _)
    obtain ⟨hb,w,hw,hwrun⟩:=ih (i+s) hiB hr
    have hlink:Legal .decision (link (A::As) D):=branch_legal_wide A B 0 0 ha hb (Nat.zero_le _) (Nat.zero_le _)
    refine ⟨hlink,s+w,by omega,?_⟩
    have hR:=run_branch_then A B F c mid (shiftConfig (width As) z) T i s w 0 0 0 ha hb hiA hsp hs (Or.inl ⟨hm,rfl⟩) hwrun hiB
    simpa [link,width,DynamicStages.shift_twice] using hR

#print axioms first_run
#print axioms linked
end ATG.PaperII.PCMRawFrameChain
