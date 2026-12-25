import PaperINativeSATLiteralRun

/-! Complete native clause and CNF scanning on a fixed assignment.
A failed clause starts the actual binary carry phase, while a fully
satisfied formula reaches the actual YES state at its right sentinel. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace PaperI.NativeSATClauseRun
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATToken PaperI.NativeSATTape
open PaperI.NativeSATLiteralRun
open ATG.PaperII.PCMDecisionCounter
open ATG.PaperII.PCMRight (set_same)
open ATG.PaperII.PCMCutoff (iter iter_add)
open ATG.PaperII

def insideBits (c : List Literal) : Bits := (c.map encodeLiteral).flatten
def formulaBits (f : CNF) : Bits := (f.map encodeClause).flatten
def clauseTrue (a : Bits) (c : List Literal) : Bool := c.any (litTrue a)
def assignmentTrue (a : Bits) (f : CNF) : Bool := f.all (clauseTrue a)
def namesFit (a : Bits) (f : CNF) : Prop := ∀ c∈f,∀ l∈c,l.zeroBasedName<a.length

theorem literals_run_uniform (pre rest : Bits) (a : Bits) (sat : Bool) (ls : List Literal)
    (hf:∀ l∈ls,l.zeroBasedName<a.length) :
    let F:=pre++insideBits ls++rest
    ∃ t,∀ T,iter (step .decision (some nativeCode) F)
      (cfg T (base (clauseMode sat)) (pre.length+1) 0 (tapeWord T a)) t=
      cfg T (base (clauseMode (sat || clauseTrue a ls))) (pre.length+(insideBits ls).length+1) 0 (tapeWord T a) := by
  induction ls generalizing pre sat with
  | nil=>exact ⟨0,fun T=>by simp [insideBits,clauseTrue,iter]⟩
  | cons l ls ih=>
    have hL : insideBits (l::ls)=encodeLiteral l++insideBits ls := by simp [insideBits]
    obtain ⟨t,ht⟩:=literal_run_uniform pre (insideBits ls++rest) a sat l (hf _ (by simp))
    obtain ⟨u,hu⟩:=ih (pre++encodeLiteral l) (sat || litTrue a l) (fun l hl=>hf l (by simp [hl]))
    refine ⟨t+u,?_⟩
    intro T
    have ht:=ht T
    have hu:=hu T
    rw [←List.append_assoc] at ht
    rw [hL,iter_add]
    have he : pre++(encodeLiteral l++insideBits ls)++rest=pre++encodeLiteral l++insideBits ls++rest := by simp [List.append_assoc]
    rw [he,ht]
    rw [show pre.length+(encodeLiteral l).length+1=(pre++encodeLiteral l).length+1 by simp]
    rw [hu]
    simp [clauseTrue,List.any_cons,List.length_append,Bool.or_assoc,Nat.add_assoc]

theorem open_read (pre rest : Bits) (T m : Nat) (a : Bits) (hm:m<2) :
    let F:=pre++tokenOpen++rest
    iter (step .decision (some nativeCode) F)
      (cfg T (base m) (pre.length+1) 0 (tapeWord T a)) 3=
      cfg T (base (clauseMode false)) (pre.length+4) 0 (tapeWord T a) := by
  dsimp only
  have h:=read_token_word pre rest T m 0 (tapeWord T a) false false false (by omega) (tape_good _ _ _)
  have hh:pre.length+4≤(pre++tokenOpen++rest).length+1 := by simp [tokenOpen]
  simpa [tokenOpen,tokenFinish,hm,clauseMode,bitNat,List.append_assoc,moveInput,moveHead,Nat.add_assoc,
    Nat.min_eq_right hh,tape_origin,tapeWord] using h

theorem close_read_true (pre rest : Bits) (T : Nat) (a : Bits) :
    let F:=pre++tokenClose++rest
    iter (step .decision (some nativeCode) F)
      (cfg T (base (clauseMode true)) (pre.length+1) 0 (tapeWord T a)) 3=
      cfg T (base 1) (pre.length+4) 0 (tapeWord T a) := by
  dsimp only
  have h:=read_token_word pre rest T 3 0 (tapeWord T a) false false true (by decide) (tape_good _ _ _)
  have hh:pre.length+4≤(pre++tokenClose++rest).length+1 := by simp [tokenClose]
  simpa [tokenClose,tokenFinish,clauseMode,bitNat,List.append_assoc,moveInput,moveHead,Nat.add_assoc,
    Nat.min_eq_right hh,tape_origin,tapeWord] using h

theorem close_read_false (pre rest : Bits) (T : Nat) (a : Bits) :
    let F:=pre++tokenClose++rest
    iter (step .decision (some nativeCode) F)
      (cfg T (base (clauseMode false)) (pre.length+1) 0 (tapeWord T a)) 3=
      cfg T 6 (pre.length+3) 1 (tapeWord T a) := by
  dsimp only
  have h:=read_token_word pre rest T 2 0 (tapeWord T a) false false true (by decide) (tape_good _ _ _)
  have hh:pre.length+3≤(pre++tokenClose++rest).length+1 := by simp [tokenClose]
  simpa [tokenClose,tokenFinish,clauseMode,bitNat,List.append_assoc,moveInput,moveHead,Nat.add_assoc,
    Nat.min_eq_right hh,tape_origin,tapeWord] using h

theorem clause_run_uniform (pre rest : Bits) (m : Nat) (a : Bits) (ls : List Literal) (hm:m<2)
    (hf:∀ l∈ls,l.zeroBasedName<a.length) :
    let F:=pre++encodeClause ls++rest
    ∃ t,∀ T,if clauseTrue a ls then
      iter (step .decision (some nativeCode) F) (cfg T (base m) (pre.length+1) 0 (tapeWord T a)) t=
        cfg T (base 1) (pre.length+(encodeClause ls).length+1) 0 (tapeWord T a)
    else
      iter (step .decision (some nativeCode) F) (cfg T (base m) (pre.length+1) 0 (tapeWord T a)) t=
        cfg T 6 (pre.length+(encodeClause ls).length) 1 (tapeWord T a) := by
  let W:=insideBits ls
  let F:=pre++encodeClause ls++rest
  have he : encodeClause ls=tokenOpen++W++tokenClose := rfl
  have hF : F=pre++tokenOpen++W++tokenClose++rest := by unfold F;rw [he];simp [List.append_assoc]
  obtain ⟨u,hu⟩:=literals_run_uniform (pre++tokenOpen) (tokenClose++rest) a false ls hf
  refine ⟨3+(u+3),?_⟩
  intro T
  have hu:=hu T
  have h0:=open_read pre (W++tokenClose++rest) T m a hm
  dsimp only at h0
  rw [show pre++tokenOpen++(W++tokenClose++rest)=F by rw [hF];simp [List.append_assoc]] at h0
  change iter (step .decision (some nativeCode) ((pre++tokenOpen)++W++(tokenClose++rest))) _ _=_ at hu
  rw [show (pre++tokenOpen)++W++(tokenClose++rest)=F by rw [hF];simp [List.append_assoc]] at hu
  have hp : (pre++tokenOpen).length+1=pre.length+4 := by simp [tokenOpen]
  rw [hp] at hu
  simp only [Bool.false_or] at hu
  by_cases hsat:clauseTrue a ls=true
  · simp only [hsat,if_true]
    rw [iter_add,h0,iter_add,hu,hsat]
    have hc:=close_read_true ((pre++tokenOpen)++W) rest T a
    dsimp only at hc
    rw [show (pre++tokenOpen++W)++tokenClose++rest=F from hF.symm] at hc
    have hp' : (pre++tokenOpen++W).length+1=(pre++tokenOpen).length+W.length+1 := by simp [Nat.add_assoc]
    rw [hp'] at hc
    change iter (step .decision (some nativeCode) F)
      (cfg T (base (clauseMode true)) ((pre++tokenOpen).length+W.length+1) 0 (tapeWord T a)) 3=_ 
    rw [hc,he]
    simp [tokenOpen,tokenClose]
    congr 1 <;> omega
  · have hfalse:clauseTrue a ls=false := Bool.eq_false_of_not_eq_true hsat
    simp only [hfalse,if_false]
    rw [iter_add,h0,iter_add,hu,hfalse]
    have hc:=close_read_false ((pre++tokenOpen)++W) rest T a
    dsimp only at hc
    rw [show (pre++tokenOpen++W)++tokenClose++rest=F from hF.symm] at hc
    have hp' : (pre++tokenOpen++W).length+1=(pre++tokenOpen).length+W.length+1 := by simp [Nat.add_assoc]
    rw [hp'] at hc
    change iter (step .decision (some nativeCode) F)
      (cfg T (base (clauseMode false)) ((pre++tokenOpen).length+W.length+1) 0 (tapeWord T a)) 3=_
    rw [hc,he]
    simp [tokenOpen,tokenClose]
    congr 1 <;> omega

theorem eof_read (F : Bits) (T m : Nat) (a : Bits) (hm:m<2) :
    step .decision (some nativeCode) F
      (cfg T (base m) (F.length+1) 0 (tapeWord T a))=
      cfg T yes (F.length+1) 0 (tapeWord T a) := by
  have h:=tick_raw F T (base m) (F.length+1) 0 (tapeWord T a)
    (by unfold base Q;omega) (tape_good _ _ _)
  rw [input_at_end,tape_origin] at h
  have he:m=0∨m=1 := by omega
  rcases he with rfl|rfl <;>
    simpa [base,actionRaw,Q,yes,hold,moveInput,moveHead,tape_origin,tapeWord] using h

/-- Satisfying a fixed assignment traverses all clauses and reaches YES;
a failed clause leaves a real carry configuration before increment. -/
theorem trial_scan_uniform (pre : Bits) (m : Nat) (a : Bits) (f : CNF) (hm:m<2)
    (hf:namesFit a f) :
    let F:=pre++formulaBits f
    ∃ t h,∀ T,if assignmentTrue a f then
      iter (step .decision (some nativeCode) F) (cfg T (base m) (pre.length+1) 0 (tapeWord T a)) t=
        cfg T yes (F.length+1) 0 (tapeWord T a)
    else
      h≤F.length+1∧
      iter (step .decision (some nativeCode) F) (cfg T (base m) (pre.length+1) 0 (tapeWord T a)) t=
        cfg T 6 h 1 (tapeWord T a) := by
  induction f generalizing pre m with
  | nil=>
    refine ⟨1,0,?_⟩
    intro T
    simp only [assignmentTrue,List.all_nil,if_true,formulaBits,List.map_nil,List.flatten_nil,List.append_nil]
    simpa [iter] using eof_read pre T m a hm
  | cons c f ih=>
    have hbits : formulaBits (c::f)=encodeClause c++formulaBits f := by simp [formulaBits]
    have hfit : ∀ l∈c,l.zeroBasedName<a.length := fun l hl=>hf c (by simp) l hl
    obtain ⟨t,ht⟩:=clause_run_uniform pre (formulaBits f) m a c hm hfit
    have hf':namesFit a f := fun c hc l hl=>hf c (by simp [hc]) l hl
    by_cases hc:clauseTrue a c=true
    · obtain ⟨u,h,hu⟩:=ih (pre++encodeClause c) 1 (by decide) hf'
      refine ⟨t+u,h,?_⟩
      intro T
      have ht:=ht T
      have hu:=hu T
      simp only [hc,if_true] at ht
      rw [hbits,←List.append_assoc]
      simp only [assignmentTrue,List.all_cons,hc,Bool.true_and]
      by_cases hsat:assignmentTrue a f=true
      · have hsat' : f.all (clauseTrue a)=true := hsat
        simp only [hsat,hsat',if_true] at hu ⊢
        rw [iter_add,ht,show pre.length+(encodeClause c).length+1=(pre++encodeClause c).length+1 by simp,hu]
      · have hn:assignmentTrue a f=false := Bool.eq_false_of_not_eq_true hsat
        have hn' : f.all (clauseTrue a)=false := hn
        simp only [hn,hn',if_false] at hu ⊢
        obtain ⟨hh,he⟩:=hu
        exact ⟨hh,by rw [iter_add,ht,show pre.length+(encodeClause c).length+1=(pre++encodeClause c).length+1 by simp,he]⟩
    · have hn:clauseTrue a c=false := Bool.eq_false_of_not_eq_true hc
      refine ⟨t,pre.length+(encodeClause c).length,?_⟩
      intro T
      have ht:=ht T
      simp only [hn,if_false] at ht
      rw [hbits,←List.append_assoc]
      simp only [assignmentTrue,List.all_cons,hn,Bool.false_and,if_false]
      exact ⟨by simp;omega,ht⟩

#print axioms literals_run_uniform
#print axioms open_read
#print axioms close_read_true
#print axioms close_read_false
#print axioms clause_run_uniform
#print axioms eof_read
#print axioms trial_scan_uniform
end PaperI.NativeSATClauseRun
