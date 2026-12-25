import PaperIIPCMVerifyClauseRun
import PaperIOrdinaryRawSemantic
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyBoundedCNF
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATTape PaperI.NativeSATLiteralRun PaperI.NativeSATClauseRun
open PCMVerifyTokens (P M mc md run)
open PCMVerifyMonitor (markerTape)
open PCMVerifyWidth (run_add)
open PCMVerifyLiteral (literalFit)
open PCMVerifyClauses (flag flag_bound flag_nil flag_cons hasWidth openRead closeRead)
open PCMCutoff (iter)

theorem literal_bound (l : Literal) :
    3+(3*(l.zeroBasedName+1)+(3+(l.zeroBasedName+1)))≤2*(encodeLiteral l).length := by
  have h:=PaperI.NativeSATStroke.strokes_length (l.zeroBasedName+1)
  unfold encodeLiteral
  cases hpos:l.positive <;> simp [hpos,tokenPos,tokenNeg,tokenEnd,h] <;> omega

theorem literalsFitBound (pre rest : Bits) (T p : Nat) (a : Bits) (sat : Bool) (ls : List Literal)
    (hf:∀ l∈ls,l.zeroBasedName<a.length) (hT:a.length≤T) (hp:p<2) :
    let F:=pre++insideBits ls++rest
    ∃ t,t≤2*(insideBits ls).length ∧ run F (mc T (2*base (clauseMode sat)+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length)) t=
      mc T (2*base (clauseMode (sat || clauseTrue a ls))+flag a p ls)
        (pre.length+(insideBits ls).length+1) 0 0 (tapeWord T a) (markerTape T a.length) := by
  induction ls generalizing pre sat p with
  | nil=>exact ⟨0,by simp,by simp [run,iter,insideBits,clauseTrue,flag_nil _ _ hp]⟩
  | cons l ls ih=>
    let n:=l.zeroBasedName+1
    let t:=3+(3*n+(3+n))
    let p':=flag a p [l]
    have hp':p'<2:=flag_bound _ _ _
    have hL:insideBits (l::ls)=encodeLiteral l++insideBits ls:=by simp [insideBits]
    have ht:=literalFit pre (insideBits ls++rest) T p a sat l (hf _ (by simp)) hT hp
    dsimp only at ht
    have hflag:(if p=1∨a.length=n then 1 else 0)=p':=by
      dsimp [p',flag,hasWidth,n]
      by_cases h':a.length=l.zeroBasedName+1
      · simp [h']
      · have hr:l.zeroBasedName+1≠a.length:=Ne.symm h'
        simp [h',hr]
    rw [hflag] at ht
    obtain ⟨u,hub,hu⟩:=ih (pre++encodeLiteral l) p' (sat || litTrue a l) (fun l hl=>hf l (by simp [hl])) hp'
    refine ⟨t+u,?_,?_⟩
    · rw [hL,List.length_append]
      have htB:t≤2*(encodeLiteral l).length:=literal_bound l
      omega
    rw [hL,run_add]
    have he:pre++(encodeLiteral l++insideBits ls)++rest=
        pre++encodeLiteral l++(insideBits ls++rest):=by simp [List.append_assoc]
    rw [he,ht]
    rw [show pre++encodeLiteral l++(insideBits ls++rest)=(pre++encodeLiteral l)++insideBits ls++rest by simp [List.append_assoc]]
    rw [show pre.length+(encodeLiteral l).length+1=(pre++encodeLiteral l).length+1 by simp]
    rw [hu]
    simp [clauseTrue,List.any_cons,List.length_append,Bool.or_assoc,Nat.add_assoc,p',flag_cons]

theorem clauseFitBound (pre rest : Bits) (T m p : Nat) (a : Bits) (ls : List Literal)
    (hm:m<2) (hp:p<2) (ha:0<a.length) (hT:a.length≤T) (hf:∀ l∈ls,l.zeroBasedName<a.length) :
    let F:=pre++encodeClause ls++rest
    ∃ t,t≤2*(encodeClause ls).length ∧ run F (mc T (2*base m+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length)) t=
      mc T (if clauseTrue a ls then 2*base 1+flag a p ls else M.q+1)
        (if clauseTrue a ls then pre.length+(encodeClause ls).length+1 else pre.length+(encodeClause ls).length)
        (if clauseTrue a ls then 0 else 1) (if clauseTrue a ls then 0 else 1)
        (tapeWord T a) (markerTape T a.length) := by
  let W:=insideBits ls
  let F:=pre++encodeClause ls++rest
  have he:encodeClause ls=tokenOpen++W++tokenClose:=rfl
  have hF:F=pre++tokenOpen++W++tokenClose++rest:=by unfold F;rw [he];simp [List.append_assoc]
  obtain ⟨u,hub,hu⟩:=literalsFitBound (pre++tokenOpen) (tokenClose++rest) T p a false ls hf hT hp
  refine ⟨3+(u+3),?_,?_⟩
  · rw [he]
    simp [tokenOpen,tokenClose,W]
    omega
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


theorem flag_append (a : Bits) (p : Nat) (ls rs : List Literal) :
    flag a (flag a p ls) rs=flag a p (ls++rs) := by
  by_cases hp:p=1 <;> by_cases hl:hasWidth a ls=true <;> by_cases hr:hasWidth a rs=true <;>
    simp [flag,hasWidth,List.any_append,hp,hl,hr] at *

theorem fittedCNF (pre : Bits) (T m p : Nat) (a : Bits) (f : CNF)
    (hm:m<2) (hp:p<2) (ha:0<a.length) (hT:a.length≤T) (hf:namesFit a f) :
    let F:=pre++formulaBits f
    ∃ t h k,t≤2*(formulaBits f).length+1 ∧
      run F (mc T (2*base m+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length)) t=
      mc T (if assignmentTrue a f=true ∧ flag a p f.flatten=1 then M.q else M.q+1)
        h k k (tapeWord T a) (markerTape T a.length) := by
  induction f generalizing pre m p with
  | nil=>
    refine ⟨1,pre.length+1,0,by simp [formulaBits],?_⟩
    have he:=PCMVerifyClauseRun.endVerdict pre T m p a hm hp ha
    simpa [formulaBits,run,iter,assignmentTrue,flag_nil _ _ hp] using he
  | cons c f ih=>
    have hbits:formulaBits (c::f)=encodeClause c++formulaBits f:=by simp [formulaBits]
    have hfit:∀ l∈c,l.zeroBasedName<a.length:=fun l hl=>hf c (by simp) l hl
    obtain ⟨t,htB,ht⟩:=clauseFitBound pre (formulaBits f) T m p a c hm hp ha hT hfit
    have hf':namesFit a f:=fun c hc l hl=>hf c (by simp [hc]) l hl
    let g:=flag a p c
    have hg:g<2:=flag_bound _ _ _
    by_cases hc:clauseTrue a c=true
    · obtain ⟨u,h,k,huB,hu⟩:=ih (pre++encodeClause c) 1 g (by decide) hg hf'
      refine ⟨t+u,h,k,?_,?_⟩
      · rw [hbits,List.length_append];omega
      · rw [hbits,←List.append_assoc,run_add]
        simp only [hc,if_true] at ht
        rw [ht,show pre.length+(encodeClause c).length+1=(pre++encodeClause c).length+1 by simp,hu]
        simp only [assignmentTrue,List.all_cons,hc,Bool.true_and,List.flatten_cons]
        rw [show flag a g f.flatten=flag a p (c++f.flatten) by exact flag_append _ _ _ _]
    · have hn:clauseTrue a c=false:=Bool.eq_false_of_not_eq_true hc
      refine ⟨t,pre.length+(encodeClause c).length,1,?_,?_⟩
      · rw [hbits,List.length_append];omega
      · rw [hbits,←List.append_assoc]
        simp only [hn,if_false] at ht
        simpa [assignmentTrue,List.all_cons,hn] using ht

#print axioms literalsFitBound
#print axioms clauseFitBound
#print axioms fittedCNF
end ATG.PaperII.PCMVerifyBoundedCNF
