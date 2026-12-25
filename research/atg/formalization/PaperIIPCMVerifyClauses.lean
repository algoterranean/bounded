import PaperIIPCMVerifyLiteral
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyClauses
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATToken PaperI.NativeSATTape PaperI.NativeSATLiteralRun PaperI.NativeSATClauseRun
open PCMVerifyTokens (P M mc md run)
open PCMVerifyMonitor (gain gain_bound markerTape marker_read marker_good)
open PCMVerifyWidth (run_add gain_zero)
open PCMVerifyLiteral (literalFit)
open PCMClockSplice (read_good)
open PCMCutoff (iter)
open PCMRight (set_same)

def hasWidth (a : Bits) (ls : List Literal) : Bool :=
  ls.any (fun l=>l.zeroBasedName+1==a.length)

def flag (a : Bits) (p : Nat) (ls : List Literal) : Nat :=
  if p=1 ∨ hasWidth a ls=true then 1 else 0

theorem flag_bound (a : Bits) (p : Nat) (ls : List Literal) : flag a p ls<2 := by unfold flag;split <;> decide

theorem flag_nil (a : Bits) (p : Nat) (hp:p<2) : flag a p []=p := by
  have h:p=0∨p=1:=by omega
  rcases h with rfl|rfl <;> rfl

theorem flag_cons (a : Bits) (p : Nat) (l : Literal) (ls : List Literal) :
    flag a (flag a p [l]) ls=flag a p (l::ls) := by
  by_cases hp:p=1 <;> by_cases hl:l.zeroBasedName+1=a.length <;> by_cases hs:hasWidth a ls=true <;>
    simp [flag,hasWidth,hp,hl,Eq.comm (a:=l.zeroBasedName+1),hs] at *

theorem literalsFit (pre rest : Bits) (T p : Nat) (a : Bits) (sat : Bool) (ls : List Literal)
    (hf:∀ l∈ls,l.zeroBasedName<a.length) (hT:a.length≤T) (hp:p<2) :
    let F:=pre++insideBits ls++rest
    ∃ t,run F (mc T (2*base (clauseMode sat)+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length)) t=
      mc T (2*base (clauseMode (sat || clauseTrue a ls))+flag a p ls)
        (pre.length+(insideBits ls).length+1) 0 0 (tapeWord T a) (markerTape T a.length) := by
  induction ls generalizing pre sat p with
  | nil=>exact ⟨0,by simp [run,iter,insideBits,clauseTrue,flag_nil _ _ hp]⟩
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
    obtain ⟨u,hu⟩:=ih (pre++encodeLiteral l) p' (sat || litTrue a l) (fun l hl=>hf l (by simp [hl])) hp'
    refine ⟨t+u,?_⟩
    rw [hL,run_add]
    have he:pre++(encodeLiteral l++insideBits ls)++rest=
        pre++encodeLiteral l++(insideBits ls++rest):=by simp [List.append_assoc]
    rw [he,ht]
    rw [show pre++encodeLiteral l++(insideBits ls++rest)=(pre++encodeLiteral l)++insideBits ls++rest by simp [List.append_assoc]]
    rw [show pre.length+(encodeLiteral l).length+1=(pre++encodeLiteral l).length+1 by simp]
    rw [hu]
    simp [clauseTrue,List.any_cons,List.length_append,Bool.or_assoc,Nat.add_assoc,p',flag_cons]

theorem origin_zero (T : Nat) (a : Bits) (ha:0<a.length) :
    (markerTape T a.length).getD 0 0=0 := by rw [marker_read _ _ _ (by omega),if_neg (by omega : 0≠a.length)]

theorem openRead (pre rest : Bits) (T m p : Nat) (a : Bits) (hm:m<2) (hp:p<2) (ha:0<a.length) :
    let F:=pre++tokenOpen++rest
    run F (mc T (2*base m+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length)) 3=
      mc T (2*base (clauseMode false)+p) (pre.length+4) 0 0 (tapeWord T a) (markerTape T a.length) := by
  dsimp only
  have h:=PCMVerifyTokens.readTokenWord pre rest T m 0 p (tapeWord T a) (markerTape T a.length) false false false
    (by omega) hp (tape_good _ _ _) (read_good _ _ (marker_good _ _))
  dsimp only at h
  rw [origin_zero T a ha,gain_zero p hp] at h
  have hle:pre.length+4≤(pre++tokenOpen++rest).length+1:=by simp [tokenOpen]
  have he:m=0∨m=1:=by omega
  rcases he with rfl|rfl <;> simpa [tokenOpen,tokenFinish,clauseMode,bitNat,moveInput,moveHead,
    List.append_assoc,Nat.add_assoc,Nat.min_eq_right hle,tape_origin,tapeWord,md,PCMVerifyMonitor.dest,
    P,PaperI.NativeSATCode.spec,Q] using h

theorem closeRead (pre rest : Bits) (T p : Nat) (a : Bits) (sat : Bool) (hp:p<2) (ha:0<a.length) :
    let F:=pre++tokenClose++rest
    run F (mc T (2*base (clauseMode sat)+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length)) 3=
      mc T (if sat then 2*base 1+p else M.q+1) (if sat then pre.length+4 else pre.length+3)
        (if sat then 0 else 1) (if sat then 0 else 1) (tapeWord T a) (markerTape T a.length) := by
  dsimp only
  have hm:clauseMode sat<8:=by cases sat <;> decide
  have h:=PCMVerifyTokens.readTokenWord pre rest T (clauseMode sat) 0 p (tapeWord T a) (markerTape T a.length) false false true
    hm hp (tape_good _ _ _) (read_good _ _ (marker_good _ _))
  dsimp only at h
  rw [origin_zero T a ha,gain_zero p hp] at h
  have hle:pre.length+4≤(pre++tokenClose++rest).length+1:=by simp [tokenClose]
  have hle':pre.length+3≤(pre++tokenClose++rest).length+1:=by omega
  cases sat <;> simpa [tokenClose,tokenFinish,clauseMode,bitNat,moveInput,moveHead,
    List.append_assoc,Nat.add_assoc,Nat.min_eq_right hle,Nat.min_eq_right hle',tape_origin,tapeWord,
    md,PCMVerifyMonitor.dest,M,PCMVerifyMonitor.spec,P,PaperI.NativeSATCode.spec,Q] using h

#print axioms flag_cons
#print axioms literalsFit
#print axioms openRead
#print axioms closeRead
end ATG.PaperII.PCMVerifyClauses
