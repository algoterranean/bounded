import PaperISparseAccept1073
import PaperIRawDecisionStop

/-! Convert a stopped physical two-work decision controller to the original
36-row search-kind native table, preserving its actual verdict and all
clock steps. The append-only output is literally empty. -/
namespace PaperI.SparseReferenceTwin1074
open PaperI.Native SparseSearchLift1073 SparseEnumeration1072
open ATG.PaperII PCMKernelClosure PCMClocked PCMEnum Loader
abbrev Twin := PCMDecisionTwin.Spec
noncomputable section
set_option maxHeartbeats 800000

def toSearch (P:Twin):PCMSearchTwin.Spec where
  q:=P.q
  action:=fun s a w v=>let r:=P.action s a w v
    ⟨r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,0⟩
  pos:=P.pos
  legal:=by
    intro s a w v hs ha hw hv
    obtain ⟨hd,hi,h1,h2,h3,h4⟩:=P.legal s a w v hs ha hw hv
    exact ⟨hd,hi,h1,h2,h3,h4,by change 0<3;decide⟩

theorem row_exact (P:Twin)(s a w v:Nat):
    liftRow (PCMSearchTwin.row (toSearch P) s a w v)=PCMDecisionTwin.row P s a w v := rfl

theorem code_exact (P:Twin):liftCode (PCMSearchTwin.code (toSearch P))=PCMDecisionTwin.code P :=by
  unfold liftCode PCMDecisionTwin.code
  congr 1
  apply List.ext_getElem
  · simp [PCMSearchTwin.code,toSearch,decision_scans]
  · intro i hi hj
    have hi':i<P.q*972:=by simpa [liftCode,PCMSearchTwin.code,toSearch,decision_scans] using hi
    have hdiv:i/27<P.q*36:=by omega
    simp only [List.getElem_map,List.getElem_range]
    change liftRow ((PCMSearchTwin.code (toSearch P)).rows.getD (i/27) (defaultRow P.q))=
      PCMDecisionTwin.row P (i/972) (i%972/243) (i%972%243/81) (i%81/27)
    unfold PCMSearchTwin.code
    simp only [toSearch,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hdiv,Option.map_some,Option.getD_some]
    change liftRow (PCMSearchTwin.row (toSearch P) (i/27/36) (i/27%36/9) (i/27%9/3) (i/27%3))=_ 
    rw [row_exact]
    have h0:i/27/36=i/972:=by omega
    have h1:i/27%36/9=i%972/243:=by omega
    have h2:i/27%9/3=i%972%243/81:=by omega
    have h3:i/27%3=i%81/27:=by omega
    rw [h0,h1,h2,h3]

theorem exact_native_state (P:Twin)(F:Word)(T t:Nat):
    (ATG.PaperII.FairProducer.iterate
      (step .search (some (PCMSearchTwin.code (toSearch P))) F)
      (initial .search (some (PCMSearchTwin.code (toSearch P))) T) t).state=
    (ATG.PaperII.FairProducer.iterate
      (step .decision (some (PCMDecisionTwin.code P)) F)
      (initial .decision (some (PCMDecisionTwin.code P)) T) t).state:=by
  have he:=iterate_exact (PCMSearchTwin.code (toSearch P)) F T t (PCMSearchTwin.code_legal _)
  rw [code_exact] at he
  exact (congrArg Config.state he).symm

def NativeReference (f:Word→Bool):Prop:=
  ∃ (E:Word) (a:Nat),0<a ∧ (parseMarked .search (mark E)).isSome=true ∧
    ∀ F:Word,term E F ((F.length+2)^a) ∧ yes E F ((F.length+2)^a)=f F

/-- Every checked native Boolean routine becomes an always-terminating
original 36-row reference at one fixed ordinary inclusive polynomial clock.
No external universality assumption and no idealized machine interpreter. -/
theorem native_reference (f:Word→Bool)(hf:BRep f):NativeReference f :=by
  obtain ⟨r,hr⟩:=hf
  obtain ⟨P,e,hP⟩:=PCMFullDecode.routine_wrapper r
  let d:=e+1
  let Q:=PCMTwoClockWrapper.spec P d
  let C:=PCMSearchTwin.code (toSearch Q)
  let a:=2*d+13
  let E:=strip (markedCode .search C)
  have hc:=PCMSearchTwin.code_legal (toSearch Q)
  have he:mark E=markedCode .search C:=by simp [E,strip,markedCode,unmark_mark]
  have hp:machine E=some C:=by unfold machine;rw [he,serialize_exact .search C hc]
  refine ⟨E,a,by dsimp [a];omega,by change (machine E).isSome=true;rw [hp];rfl,?_⟩
  intro F
  let b:=F.length+2
  let L:=b^d
  let T:=b^a
  obtain ⟨hcap,hbound⟩:=PCMFullClockWrapper.wrapper_bound b d (by dsimp [b];omega)
  obtain ⟨t,c,ht,hrun,hv⟩:=PCMTwoClockWrapper.full_run P d F T hcap
  have htT:t≤T:=ht.trans hbound
  have hterm:Q.q≤c.state:=by
    rw [hv]
    split <;> simp [Q,PCMTwoClockWrapper.spec]
  let run:=step .decision (some (PCMDecisionTwin.code Q)) F
  have hfreeze:∀ u,PCMCutoff.iter run c u=c:=by
    intro u;induction u with
    | zero=>rfl
    | succ u ih=>rw [PCMCutoff.iter,ih];exact terminal_frozen hterm
  have hlast:PCMCutoff.iter run (initial .decision (some (PCMDecisionTwin.code Q)) T) T=c:=by
    have he' := PCMCutoff.iter_add run (initial .decision (some (PCMDecisionTwin.code Q)) T) t (T-t)
    rw [show t+(T-t)=T by omega] at he'
    rw [he']
    change PCMCutoff.iter run (PCMCutoff.iter run (initial .decision (some (PCMDecisionTwin.code Q)) T) t) (T-t)=c
    rw [show PCMCutoff.iter run (initial .decision (some (PCMDecisionTwin.code Q)) T) t=c from hrun]
    exact hfreeze _
  have hstate:(result E F T).state=c.state:=by
    unfold result
    rw [hp]
    have hs:=exact_native_state Q F T T
    have hstate2 : (ATG.PaperII.FairProducer.iterate run (initial .decision (some (PCMDecisionTwin.code Q)) T) T).state=c.state:=by
      rw [←PaperI.RawSearchDecisionCompiler.iter_to_fair,hlast]
    exact hs.trans hstate2
  have hval:((PCMSimulatedPrefix.srcRun P F L L).state==P.q)=f F:=by
    rw [←PaperI.RawSearchDecisionCompiler.sourceDecisionBit P e F]
    have he' :=hP F
    rw [PCMFullClockWrapper.clock_preserving] at he'
    exact he'.trans (hr F)
  change codeQ (machine E)≤(result E F T).state ∧
    decide ((result E F T).state=codeQ (machine E))=f F
  rw [hp,hstate,hv]
  change Q.q≤(if _ then Q.q else Q.q+1) ∧ decide ((if _ then Q.q else Q.q+1)=Q.q)=f F
  rw [hval]
  cases f F <;> simp

#print axioms code_exact
#print axioms exact_native_state
#print axioms native_reference
end
end PaperI.SparseReferenceTwin1074
