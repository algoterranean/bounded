import PaperIConventionalSimulation
import PaperIConventionalSourcePoison
import PaperIIPCMBooleanComp

/-! Alternative actual native source compiler route: no PNP clean
transducer hypothesis is necessary if the streaming output admits WRep.
The established actual native machine-level composition and initialized
single tape simulation suffice. -/
namespace PaperI.ConventionalDecode
open PNP.Strings PNP.Problems PNP.Complexity PNP.Intuitionistic.SATArithmetic
open ATG.PaperII PaperI.Native PaperI.RawSearchDecisionCompiler
open PCMKernelClosure PCMClocked PCMEnum PCMCutoff
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

theorem native_poly_routine (h:NativePolySAT) :
    ∃ r:Routine,∀ F:Word,decisionValue r (mark F)=true ↔ nativeSATLanguage F := by
  obtain ⟨E,C,d,hd,hp,h⟩:=h
  let r:Routine:=⟨E,List.replicate (d-1) false⟩
  refine ⟨r,?_⟩
  intro F
  obtain ⟨t,cs,v,ht,hh,hs,hv⟩:=h F
  let Q:=(F.length+2)^d
  let f:=step .decision (some C) F
  have hdeg:r.degree=d:=by simp [r,Routine.degree];omega
  have hcs:cs=makeChain f (initial .decision (some C) t) t:=by
    apply chain_unique f hh.1.2.2 (makeChain_valid _ _ _)
    · rw [hh.1.2.1,makeChain_head]
    · rw [hh.1.1,makeChain_length]
  have hsmall:(iter f (initial .decision (some C) t) t).state=(if v then C.q else C.q+1):=by
    rw [iter_chain,←hcs];exact hs
  have hlegal:Loader.Legal .decision C:=by
    obtain ⟨body,he,hq,hl,hr,ha⟩:=parseMarked_exact hp
    exact ⟨hq,(parseMarked_rows hp).1,ha⟩
  have hpad:=FairProducer.pad_iterate .decision C F t (Q-t) t (Loader.serialize_exact _ _ hlegal) le_rfl
  have hT:t≤Q:=ht
  rw [show t+(Q-t)=Q by omega,←iter_to_fair,←iter_to_fair] at hpad
  have hbig:(iter f (initial .decision (some C) Q) t).state=(if v then C.q else C.q+1):=by
    rw [show iter f (initial .decision (some C) Q) t= _ from hpad]
    exact hsmall
  have hfreeze:∀ n,iter f (iter f (initial .decision (some C) Q) t) n=iter f (initial .decision (some C) Q) t:=by
    intro n
    induction n with
    | zero=>rfl
    | succ n ih=>
      rw [iter,ih]
      apply terminal_frozen
      rw [hbig];cases v <;> simp
  have hlast:(iter f (initial .decision (some C) Q) Q).state=(if v then C.q else C.q+1):=by
    calc
      _ = (iter f (initial .decision (some C) Q) (t+(Q-t))).state := by rw [show t+(Q-t)=Q by omega]
      _ = _ := by rw [iter_add,hfreeze];exact hbig
  have hval:decisionValue r (mark F)=v:=by
    unfold decisionValue actualLast
    rw [hdeg]
    change (match (do let D ← parseMarked .decision E
                      let raw ← unmark (mark F)
                      let n:=(raw.length+2)^d
                      some (D,(makeChain (step .decision (some D) raw) (initial .decision (some D) n) n).getD n (initial .decision (some D) n))) with
                 | none=>false
                 | some (D,z)=>z.state==D.q)=v
    simp only [hp,unmark_mark,Bind.bind,Option.bind]
    change (((makeChain f (initial .decision (some C) Q) Q).getD Q (initial .decision (some C) Q)).state == C.q) = v
    rw [←iter_chain,hlast]
    cases v <;> simp
  rw [hval]
  exact hv

theorem native_stream_source_inP (h:NativePolySAT) (g:Word→Word)
    (hg:WRep g)
    (hgood:∀ w f,Decoded 0 [] [] w f→g w=orderedCore f)
    (hbad:∀ w,decode w=none→(g w).length%3=1) : inP MachineComplexity.language := by
  obtain ⟨r,hr⟩:=native_poly_routine h
  obtain ⟨R,hR⟩:=PCMBooleanComp.boolComp (decisionRaw r) g (decisionRaw_rep r) hg
  obtain ⟨E,C,d,hd,hp,hT⟩:=total_decision_of_routine R
  apply ConventionalInit.total_native_runner_inP MachineComplexity.language E C d hd hp
  intro F
  obtain ⟨t,cs,ht,hfirst,hfinal⟩:=hT F
  refine ⟨t,cs,decisionRaw r (g F),ht,hfirst,?_,?_⟩
  · rwa [hR F] at hfinal
  · exact (hr (g F)).trans (source_translation_sat F (g F) (hgood F) (hbad F)).symm

#print axioms native_poly_routine
#print axioms native_stream_source_inP
end
end PaperI.ConventionalDecode
