import PaperIIPCMVerifyClauses
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyClauseRun
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATTape PaperI.NativeSATLiteralRun PaperI.NativeSATClauseRun
open PCMVerifyTokens (P M mc md run)
open PCMVerifyMonitor (gain markerTape marker_good)
open PCMVerifyWidth (run_add gain_zero)
open PCMVerifyClauses (flag flag_bound literalsFit openRead closeRead origin_zero)
open PCMClockSplice (read_good)
open PCMCutoff (iter)
open PCMRight (set_same)

/-- Full physical fitted-clause run includes actual lexical open/token
reads, all literal tests, true marker-width flag and immediate real
reject instead of binary carry on an unsatisfied clause. -/
theorem clauseFit (pre rest : Bits) (T m p : Nat) (a : Bits) (ls : List Literal)
    (hm:m<2) (hp:p<2) (ha:0<a.length) (hT:a.length≤T) (hf:∀ l∈ls,l.zeroBasedName<a.length) :
    let F:=pre++encodeClause ls++rest
    ∃ t,run F (mc T (2*base m+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length)) t=
      mc T (if clauseTrue a ls then 2*base 1+flag a p ls else M.q+1)
        (if clauseTrue a ls then pre.length+(encodeClause ls).length+1 else pre.length+(encodeClause ls).length)
        (if clauseTrue a ls then 0 else 1) (if clauseTrue a ls then 0 else 1)
        (tapeWord T a) (markerTape T a.length) := by
  let W:=insideBits ls
  let F:=pre++encodeClause ls++rest
  have he:encodeClause ls=tokenOpen++W++tokenClose:=rfl
  have hF:F=pre++tokenOpen++W++tokenClose++rest:=by unfold F;rw [he];simp [List.append_assoc]
  obtain ⟨u,hu⟩:=literalsFit (pre++tokenOpen) (tokenClose++rest) T p a false ls hf hT hp
  refine ⟨3+(u+3),?_⟩
  change run F _ (3+(u+3))=_
  have h0:=openRead pre (W++tokenClose++rest) T m p a hm hp ha
  dsimp only at h0
  rw [show pre++tokenOpen++(W++tokenClose++rest)=F by rw [hF];simp [List.append_assoc]] at h0
  change run ((pre++tokenOpen)++W++(tokenClose++rest)) _ u=_ at hu
  rw [show (pre++tokenOpen)++W++(tokenClose++rest)=F by rw [hF];simp [List.append_assoc],
    show (pre++tokenOpen).length+1=pre.length+4 by simp [tokenOpen]] at hu
  rw [run_add,h0,run_add,hu]
  simp only [Bool.false_or]
  have hc:=closeRead ((pre++tokenOpen)++W) rest T (flag a p ls) a (clauseTrue a ls) (flag_bound _ _ _) ha
  dsimp only at hc
  rw [show pre++tokenOpen++W++tokenClose++rest=F from hF.symm] at hc
  rw [show (pre++tokenOpen).length+(insideBits ls).length+1=(pre++tokenOpen++W).length+1 by simp [W,Nat.add_assoc]]
  rw [hc]
  cases hsat:clauseTrue a ls <;> simp [he,hsat,tokenOpen,tokenClose,W,Nat.add_assoc] <;> omega

/-- The true source right sentinel is sampled. Nonempty assignment
accepts only if the width marker was already genuinely observed. -/
theorem endVerdict (F : Bits) (T m p : Nat) (a : Bits) (hm:m<2) (hp:p<2) (ha:0<a.length) :
    step .decision (some (PCMDecisionTwin.code M)) F
      (mc T (2*base m+p) (F.length+1) 0 0 (tapeWord T a) (markerTape T a.length))=
      mc T (if p=1 then M.q else M.q+1) (F.length+1) 0 0 (tapeWord T a) (markerTape T a.length) := by
  have hs:base m<Q:=by unfold base Q;omega
  have hn:base m≠6:=by unfold base;omega
  have h:=PCMVerifyTokens.rawStep F T (base m) (F.length+1) 0 p (tapeWord T a) (markerTape T a.length)
    hs hn hp (tape_good _ _ _) (read_good _ _ (marker_good _ _))
  rw [input_at_end,origin_zero T a ha,gain_zero p hp] at h
  have hm':m=0∨m=1:=by omega
  rcases hm' with rfl|rfl <;> simpa [base,actionRaw,Q,yes,hold,moveInput,moveHead,tape_origin,tapeWord,md,
    PCMVerifyMonitor.dest, M,PCMVerifyMonitor.spec,P,PaperI.NativeSATCode.spec] using h

#print axioms clauseFit
#print axioms endVerdict
end ATG.PaperII.PCMVerifyClauseRun
