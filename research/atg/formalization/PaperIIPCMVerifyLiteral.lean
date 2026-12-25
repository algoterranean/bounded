import PaperIIPCMVerifyWidth
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyLiteral
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATToken PaperI.NativeSATTape PaperI.NativeSATLiteralRun
open PCMVerifyTokens (P M mc md run)
open PCMVerifyMonitor (gain gain_bound gain_idem markerTape marker_read marker_good)
open PCMVerifyWidth (run_add visits visits_bound marker_visits gain_zero signRead strokeScan endReadFit endReadOverflow)
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)
open PCMRight (set_same)

theorem rewindStep (F : Bits) (T s h k p : Nat) (a : Bits)
    (hs:s=7 ∨ s=8) (hh:h≤F.length+1) (hk:0<k) (hka:k<a.length) (hT:a.length≤T) (hp:p<2) :
    step .decision (some (PCMDecisionTwin.code M)) F
      (mc T (2*s+p) h k k (tapeWord T a) (markerTape T a.length))=
      mc T (2*s+p) h (k-1) (k-1) (tapeWord T a) (markerTape T a.length) := by
  have hsl:s<Q:=by unfold Q;omega
  have hsn:s≠6:=by omega
  have h:=PCMVerifyTokens.rawStep F T s h k p (tapeWord T a) (markerTape T a.length)
    hsl hsn hp (tape_good _ _ _) (read_good _ _ (marker_good _ _))
  have hpw:=tape_positive T a k hk (by omega)
  have hn:(tapeWord T a).getD k 0≠0:=by omega
  have hn':(tapeWord T a)[k]?.getD 0≠0:=by simpa only [List.getD_eq_getElem?_getD] using hn
  have hv:(markerTape T a.length).getD k 0=0:=by rw [marker_read _ _ _ (by omega),if_neg (by omega : k≠a.length)]
  rw [hv,gain_zero p hp] at h
  rcases hs with rfl|rfl
  all_goals simpa [actionRaw,hn,hn',moveInput,moveHead,Nat.min_eq_right hh,set_same,
    md,PCMVerifyMonitor.dest,P,PaperI.NativeSATCode.spec,Q] using h

theorem rewindFinish (F : Bits) (T s h k p : Nat) (a : Bits)
    (hs:s=7∨s=8) (hh:h≤F.length+1) (hka:k<a.length) (hT:a.length≤T) (hp:p<2) :
    run F (mc T (2*s+p) h k k (tapeWord T a) (markerTape T a.length)) (k+1)=
      mc T (2*base (s-5)+p) h 0 0 (tapeWord T a) (markerTape T a.length) := by
  induction k with
  | zero=>
    have hsl:s<Q:=by unfold Q;omega
    have hsn:s≠6:=by omega
    have h:=PCMVerifyTokens.rawStep F T s h 0 p (tapeWord T a) (markerTape T a.length)
      hsl hsn hp (tape_good _ _ _) (read_good _ _ (marker_good _ _))
    have hv:(markerTape T a.length).getD 0 0=0:=by rw [marker_read _ _ _ (by omega),if_neg (by omega : 0≠a.length)]
    rw [hv,gain_zero p hp] at h
    rcases hs with rfl|rfl
    all_goals simpa [run,iter,actionRaw,tape_origin,hold,moveInput,moveHead,Nat.min_eq_right hh,set_same,
      md,PCMVerifyMonitor.dest,P,PaperI.NativeSATCode.spec,Q,tapeWord] using h
  | succ k ih=>
    rw [show k+1+1=1+(k+1) by omega,run_add]
    have heStep:=rewindStep F T s h (k+1) p a hs hh (by omega) hka hT hp
    have h':run F (mc T (2*s+p) h (k+1) (k+1) (tapeWord T a) (markerTape T a.length)) 1=
      mc T (2*s+p) h k k (tapeWord T a) (markerTape T a.length):=by simpa [run,iter] using heStep
    rw [h']
    exact ih (by omega)

def afterName (T a n p : Nat) : Nat :=
  let B:=markerTape T a
  gain (visits B 0 (gain p (B.getD 0 0)) n) (B.getD n 0)

theorem afterName_bound (T a n p : Nat) : afterName T a n p<2:=gain_bound _ _

/-- The exact marker observation after one unary name includes its final
cell. A valid fitting name hits the width marker iff its one-based
index equals assignment length. -/
theorem afterName_exact (T a n p : Nat) (hn:n≤T) :
    afterName T a n p=(if p=1 ∨ a≤n then 1 else 0) := by
  have hv:afterName T a n p=1 ↔ p=1∨a≤n := by
    unfold afterName
    rw [PCMVerifyMonitor.gain_iff,marker_visits _ _ _ _ _ (by omega),PCMVerifyMonitor.gain_iff]
    rw [marker_read T a 0 (by omega),marker_read T a n hn]
    by_cases h0:a=0
    · subst a;simp
    · by_cases he:a=n
      · simp [he,show n≠0 by omega]
      · have hh:n≠a:=Ne.symm he
        have hz:0≠a:=Ne.symm h0
        simp [hz,hh,show (a<n ↔ a≤n) by omega]
  have hb:=afterName_bound T a n p
  by_cases h:p=1∨a≤n
  · rw [if_pos h];exact hv.mpr h
  · rw [if_neg h]
    have hn':afterName T a n p≠1:=fun e=>h (hv.mp e)
    omega

/-- Exact single valid fitting literal: sign read, every actual unary
stroke, end-token read, and genuine rewind to the blank origin. -/
theorem literalFit (pre rest : Bits) (T p : Nat) (a : Bits) (sat : Bool) (l : Literal)
    (hj:l.zeroBasedName<a.length) (hT:a.length≤T) (hp:p<2) :
    let n:=l.zeroBasedName+1
    let F:=pre++encodeLiteral l++rest
    run F (mc T (2*base (clauseMode sat)+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length))
      (3+(3*n+(3+n)))=
      mc T (2*base (clauseMode (sat || litTrue a l))+(if p=1∨a.length=n then 1 else 0))
        (pre.length+(encodeLiteral l).length+1) 0 0 (tapeWord T a) (markerTape T a.length) := by
  let n:=l.zeroBasedName+1
  let B:=markerTape T a.length
  let sign:=if l.positive then tokenPos else tokenNeg
  let strokes:=(List.replicate n tokenStroke).flatten
  let F:=pre++encodeLiteral l++rest
  have hsignLen:sign.length=3:=by unfold sign;split <;> rfl
  have hsLen:strokes.length=3*n:=PaperI.NativeSATStroke.strokes_length _
  have hl:encodeLiteral l=sign++strokes++tokenEnd:=by simp [encodeLiteral,sign,strokes,n,List.append_assoc]
  have hF:F=(pre++sign)++strokes++tokenEnd++rest:=by unfold F;rw [hl];simp [List.append_assoc]
  let f:=gain p (B.getD 0 0)
  have hf:f<2:=gain_bound _ _
  let v:=visits B 0 f n
  have hv:v<2:=visits_bound _ _ _ _ hf
  let g:=gain v (B.getD n 0)
  have hg:g<2:=gain_bound _ _
  change run F _ (3+(3*n+(3+n)))=_
  rw [run_add]
  have hS:=signRead pre (strokes++tokenEnd++rest) T a B sat l.positive p hp (marker_good _ _)
  dsimp only at hS
  change run (pre++sign++(strokes++tokenEnd++rest)) _ 3=_ at hS
  rw [show pre++sign++(strokes++tokenEnd++rest)=F by rw [hF];simp [List.append_assoc]] at hS
  rw [hS,run_add]
  have hSt:=strokeScan (pre++sign) (tokenEnd++rest) T (literalMode sat l.positive) 0 n f a B
    (literalMode_bounds _ _).1 (literalMode_bounds _ _).2 hf (marker_good _ _)
  dsimp only at hSt
  change run ((pre++sign)++strokes++(tokenEnd++rest)) _ _=_ at hSt
  rw [show (pre++sign)++strokes++(tokenEnd++rest)=F by rw [hF];simp [List.append_assoc],
    show (pre++sign).length+1=pre.length+4 by simp [hsignLen]] at hSt
  rw [hSt,run_add]
  let u:=sat || (a.getD l.zeroBasedName false==l.positive)
  have hh:=endReadFit ((pre++sign)++strokes) rest T l.zeroBasedName v a B sat l.positive hj hv (marker_good _ _)
  dsimp only at hh
  rw [show (pre++sign++strokes)++tokenEnd++rest=F from hF.symm] at hh
  rw [show (pre++sign++strokes).length+1=pre.length+4+3*n by simp [hsignLen,hsLen];omega] at hh
  change run F (mc T (2*base (literalMode sat l.positive)+v) (pre.length+4+3*n) n n (tapeWord T a) B) 3=
    mc T (2*rewindMode u+g) ((pre++sign++strokes).length+4) l.zeroBasedName l.zeroBasedName (tapeWord T a) B at hh
  simp only [Nat.zero_add]
  have hpos0:(pre++sign).length+3*n+1=pre.length+4+3*n:=by simp [hsignLen];omega
  rw [hpos0,hh]
  have hstay:(pre++sign++strokes).length+4≤F.length+1:=by rw [hF];simp [tokenEnd];omega
  have hu:rewindMode u=7∨rewindMode u=8:=by unfold rewindMode;split <;> decide
  have hr:=rewindFinish F T (rewindMode u) ((pre++sign++strokes).length+4) l.zeroBasedName g a hu hstay hj hT hg
  change run F _ n=_ at hr
  rw [hr]
  have hflag:g=(if p=1∨a.length=n then 1 else 0):=by
    change afterName T a.length n p=_
    rw [afterName_exact _ _ _ _ (by dsimp [n];omega)]
    have he:a.length≤n↔a.length=n:=by dsimp [n];omega
    simp [he]
  have heMode:base (rewindMode u-5)=base (clauseMode u):=by cases u <;> rfl
  rw [hflag,heMode,litTrue_getD _ _ hj]
  have hpos:(pre++sign++strokes).length+4=pre.length+(encodeLiteral l).length+1:=by rw [hl];simp [tokenEnd];omega
  rw [hpos]

#print axioms rewindFinish
#print axioms afterName_exact
#print axioms literalFit
end ATG.PaperII.PCMVerifyLiteral
