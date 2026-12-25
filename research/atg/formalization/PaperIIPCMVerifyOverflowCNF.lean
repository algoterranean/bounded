import PaperIIPCMVerifyOverflow
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyOverflowCNF
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATTape PaperI.NativeSATLiteralRun PaperI.NativeSATClauseRun
open PCMVerifyTokens (P M mc md run)
open PCMVerifyMonitor (gain gain_bound markerTape marker_good)
open PCMVerifyWidth (run_add)
open PCMVerifyClauses (flag flag_bound)
open PCMVerifyBoundedCNF (clauseFitBound)
open PCMVerifyOverflow (literalsOverflow)
open PCMClockSplice (read_good)
open PCMCutoff (iter)

theorem openReadAny (pre rest : Bits) (T m p : Nat) (a : Bits) (hm:m<2) (hp:p<2) :
    let F:=pre++tokenOpen++rest
    run F (mc T (2*base m+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length)) 3=
      mc T (2*base (clauseMode false)+gain p ((markerTape T a.length).getD 0 0)) (pre.length+4) 0 0
        (tapeWord T a) (markerTape T a.length) := by
  dsimp only
  have h:=PCMVerifyTokens.readTokenWord pre rest T m 0 p (tapeWord T a) (markerTape T a.length) false false false
    (by omega) hp (tape_good _ _ _) (read_good _ _ (marker_good _ _))
  have hle:pre.length+4≤(pre++tokenOpen++rest).length+1:=by simp [tokenOpen]
  have he:m=0∨m=1:=by omega
  rcases he with rfl|rfl <;> simpa [tokenOpen,tokenFinish,clauseMode,bitNat,moveInput,moveHead,
    List.append_assoc,Nat.add_assoc,Nat.min_eq_right hle,tape_origin,tapeWord,md,PCMVerifyMonitor.dest,
    P,PaperI.NativeSATCode.spec,Q] using h

theorem closeFalseAny (pre rest : Bits) (T p : Nat) (a : Bits) (hp:p<2) :
    let F:=pre++tokenClose++rest
    run F (mc T (2*base (clauseMode false)+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length)) 3=
      mc T (M.q+1) (pre.length+3) 1 1 (tapeWord T a) (markerTape T a.length) := by
  dsimp only
  have h:=PCMVerifyTokens.readTokenWord pre rest T (clauseMode false) 0 p (tapeWord T a) (markerTape T a.length) false false true
    (by decide) hp (tape_good _ _ _) (read_good _ _ (marker_good _ _))
  have hle:pre.length+3≤(pre++tokenClose++rest).length+1:=by simp [tokenClose]
  simpa [tokenClose,tokenFinish,clauseMode,bitNat,moveInput,moveHead,
    List.append_assoc,Nat.add_assoc,Nat.min_eq_right hle,tape_origin,tapeWord,
    md,PCMVerifyMonitor.dest,M,PCMVerifyMonitor.spec,P,PaperI.NativeSATCode.spec,Q] using h

theorem clauseOverflow (pre rest : Bits) (T m p : Nat) (a : Bits) (ls : List Literal)
    (hm:m<2) (hp:p<2) (hT:a.length≤T) (hf:∃ l∈ls,a.length≤l.zeroBasedName) :
    let F:=pre++encodeClause ls++rest
    ∃ t h k,t≤2*(encodeClause ls).length ∧
      run F (mc T (2*base m+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length)) t=
        mc T (M.q+1) h k k (tapeWord T a) (markerTape T a.length) := by
  let W:=insideBits ls
  let F:=pre++encodeClause ls++rest
  let p':=gain p ((markerTape T a.length).getD 0 0)
  have hp':p'<2:=gain_bound _ _
  have he:encodeClause ls=tokenOpen++W++tokenClose:=rfl
  have hF:F=pre++tokenOpen++W++tokenClose++rest:=by unfold F;rw [he];simp [List.append_assoc]
  obtain ⟨u,h,k,huB,hu⟩:=literalsOverflow (pre++tokenOpen) (tokenClose++rest) T p' a false ls hf hT hp'
  refine ⟨3+u,h,k,?_,?_⟩
  · rw [he];simp [tokenOpen,tokenClose,W];omega
  change run F _ (3+u)=_
  have h0:=openReadAny pre (W++tokenClose++rest) T m p a hm hp
  dsimp only at h0
  rw [show pre++tokenOpen++(W++tokenClose++rest)=F by rw [hF];simp [List.append_assoc]] at h0
  change run ((pre++tokenOpen)++W++(tokenClose++rest)) _ u=_ at hu
  rw [show (pre++tokenOpen)++W++(tokenClose++rest)=F by rw [hF];simp [List.append_assoc],
    show (pre++tokenOpen).length+1=pre.length+4 by simp [tokenOpen]] at hu
  rw [run_add,h0,hu]

theorem emptyClauseReject (pre rest : Bits) (T m p : Nat) (a : Bits) (hm:m<2) (hp:p<2) :
    let F:=pre++encodeClause []++rest
    run F (mc T (2*base m+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length)) 6=
      mc T (M.q+1) (pre.length+6) 1 1 (tapeWord T a) (markerTape T a.length) := by
  let F:=pre++encodeClause []++rest
  have hF:F=pre++tokenOpen++tokenClose++rest:=by simp [F,encodeClause,List.append_assoc]
  change run F _ 6=_
  have h0:=openReadAny pre (tokenClose++rest) T m p a hm hp
  dsimp only at h0
  rw [show pre++tokenOpen++(tokenClose++rest)=F by rw [hF];simp [List.append_assoc]] at h0
  have h1:=closeFalseAny (pre++tokenOpen) rest T (gain p ((markerTape T a.length).getD 0 0)) a (gain_bound _ _)
  dsimp only at h1
  rw [←hF,show (pre++tokenOpen).length+1=pre.length+4 by simp [tokenOpen],
    show (pre++tokenOpen).length+3=pre.length+6 by simp [tokenOpen]] at h1
  rw [show 6=3+3 by decide,run_add,h0,h1]

/-- Any genuinely encoded CNF containing an out-of-range name is
rejected in its actual physical run, even if a preceding clause fails
earlier. No assumption that the other literals fit. -/
theorem cnfOverflow (pre : Bits) (T m p : Nat) (a : Bits) (f : CNF)
    (hm:m<2) (hp:p<2) (ha:0<a.length) (hT:a.length≤T)
    (hf:∃ c∈f,∃ l∈c,a.length≤l.zeroBasedName) :
    let F:=pre++formulaBits f
    ∃ t h k,t≤2*(formulaBits f).length ∧
      run F (mc T (2*base m+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length)) t=
        mc T (M.q+1) h k k (tapeWord T a) (markerTape T a.length) := by
  induction f generalizing pre m p with
  | nil=>simp at hf
  | cons c f ih=>
    have hbits:formulaBits (c::f)=encodeClause c++formulaBits f:=by simp [formulaBits]
    by_cases hc:∃ l∈c,a.length≤l.zeroBasedName
    · obtain ⟨t,h,k,htB,ht⟩:=clauseOverflow pre (formulaBits f) T m p a c hm hp hT hc
      refine ⟨t,h,k,?_,?_⟩
      · rw [hbits,List.length_append];omega
      · rw [hbits,←List.append_assoc];exact ht
    · have hfit:∀ l∈c,l.zeroBasedName<a.length:=fun l hl=>by
        by_contra! h;exact hc ⟨l,hl,h⟩
      have hf':∃ c∈f,∃ l∈c,a.length≤l.zeroBasedName:=by
        obtain ⟨d,hd,l,hl,hb⟩:=hf
        rcases List.mem_cons.mp hd with rfl|hd
        · exact False.elim (hc ⟨l,hl,hb⟩)
        · exact ⟨d,hd,l,hl,hb⟩
      obtain ⟨t,htB,ht⟩:=clauseFitBound pre (formulaBits f) T m p a c hm hp ha hT hfit
      by_cases hsat:clauseTrue a c=true
      · obtain ⟨u,h,k,huB,hu⟩:=ih (pre++encodeClause c) 1 (flag a p c) (by decide) (flag_bound _ _ _) hf'
        refine ⟨t+u,h,k,?_,?_⟩
        · rw [hbits,List.length_append];omega
        · rw [hbits,←List.append_assoc,run_add]
          simp only [hsat,if_true] at ht
          rw [ht,show pre.length+(encodeClause c).length+1=(pre++encodeClause c).length+1 by simp]
          exact hu
      · have hn:clauseTrue a c=false:=Bool.eq_false_of_not_eq_true hsat
        refine ⟨t,pre.length+(encodeClause c).length,1,?_,?_⟩
        · rw [hbits,List.length_append];omega
        · rw [hbits,←List.append_assoc]
          simpa [hn] using ht

theorem emptyAssignmentReject (pre : Bits) (T m p : Nat) (f : CNF)
    (hm:m<2) (hp:p<2) (hf:f≠[]) :
    let F:=pre++formulaBits f
    ∃ t h k,t≤2*(formulaBits f).length ∧
      run F (mc T (2*base m+p) (pre.length+1) 0 0 (tapeWord T []) (markerTape T 0)) t=
        mc T (M.q+1) h k k (tapeWord T []) (markerTape T 0) := by
  cases f with
  | nil=>contradiction
  | cons c f=>
    have hbits:formulaBits (c::f)=encodeClause c++formulaBits f:=by simp [formulaBits]
    cases c with
    | nil=>
      refine ⟨6,pre.length+6,1,?_,?_⟩
      · rw [hbits];simp [encodeClause,tokenOpen,tokenClose];omega
      · rw [hbits,←List.append_assoc];exact emptyClauseReject pre (formulaBits f) T m p [] hm hp
    | cons l c=>
      have hbad:∃ j∈l::c,([]:Bits).length≤j.zeroBasedName:=⟨l,by simp,by simp⟩
      obtain ⟨t,h,k,htB,ht⟩:=clauseOverflow pre (formulaBits f) T m p [] (l::c) hm hp (by simp) hbad
      refine ⟨t,h,k,?_,?_⟩
      · rw [hbits,List.length_append];omega
      · rw [hbits,←List.append_assoc];exact ht

#print axioms clauseOverflow
#print axioms cnfOverflow
#print axioms emptyAssignmentReject
end ATG.PaperII.PCMVerifyOverflowCNF
