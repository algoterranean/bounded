import PaperIIPCMVerifyPreparedPositive
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyOverflow
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATToken PaperI.NativeSATTape PaperI.NativeSATLiteralRun PaperI.NativeSATClauseRun
open PCMVerifyTokens (P M mc md run)
open PCMVerifyMonitor (gain gain_bound markerTape marker_read marker_good)
open PCMVerifyWidth (run_add visits visits_bound marker_visits gain_zero signRead strokeScan endReadFit endReadOverflow)
open PCMVerifyLiteral (literalFit)
open PCMVerifyClauses (flag flag_bound)
open PCMVerifyBoundedCNF (literal_bound clauseFitBound)
open PCMClockSplice (read_good)
open PCMCutoff (iter)
theorem literalOverflow (pre rest : Bits) (T p : Nat) (a : Bits) (sat : Bool) (l : Literal)
    (hj:a.length≤l.zeroBasedName) (hp:p<2) :
    let n:=l.zeroBasedName+1
    let F:=pre++encodeLiteral l++rest
    run F (mc T (2*base (clauseMode sat)+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length))
      (3+(3*n+3))=
      mc T (M.q+1) (pre.length+(encodeLiteral l).length) n n (tapeWord T a) (markerTape T a.length) := by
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
  change run F _ (3+(3*n+3))=_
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
  rw [hSt]
  have hh:=endReadOverflow ((pre++sign)++strokes) rest T l.zeroBasedName v a B sat l.positive hj hv (marker_good _ _)
  dsimp only at hh
  rw [show (pre++sign++strokes)++tokenEnd++rest=F from hF.symm] at hh
  rw [show (pre++sign++strokes).length+1=pre.length+4+3*n by simp [hsignLen,hsLen];omega] at hh
  change run F (mc T (2*base (literalMode sat l.positive)+v) (pre.length+4+3*n) n n (tapeWord T a) B) 3=
    mc T (M.q+1) ((pre++sign++strokes).length+3) n n (tapeWord T a) B at hh
  simp only [Nat.zero_add]
  have hpos0:(pre++sign).length+3*n+1=pre.length+4+3*n:=by simp [hsignLen];omega
  rw [hpos0,hh]
  have hpos:(pre++sign++strokes).length+3=pre.length+(encodeLiteral l).length:=by rw [hl];simp [tokenEnd];omega
  rw [hpos]

theorem literalsOverflow (pre rest : Bits) (T p : Nat) (a : Bits) (sat : Bool) (ls : List Literal)
    (hbad:∃ l∈ls,a.length≤l.zeroBasedName) (hT:a.length≤T) (hp:p<2) :
    let F:=pre++insideBits ls++rest
    ∃ t h k,t≤2*(insideBits ls).length ∧
      run F (mc T (2*base (clauseMode sat)+p) (pre.length+1) 0 0 (tapeWord T a) (markerTape T a.length)) t=
        mc T (M.q+1) h k k (tapeWord T a) (markerTape T a.length) := by
  induction ls generalizing pre sat p with
  | nil=>simp at hbad
  | cons l ls ih=>
    let n:=l.zeroBasedName+1
    have hL:insideBits (l::ls)=encodeLiteral l++insideBits ls:=by simp [insideBits]
    by_cases hb:a.length≤l.zeroBasedName
    · let t:=3+(3*n+3)
      refine ⟨t,pre.length+(encodeLiteral l).length,n,?_,?_⟩
      · rw [hL,List.length_append]
        have h:=literal_bound l
        dsimp [t,n] at *;omega
      · rw [hL,show pre++(encodeLiteral l++insideBits ls)++rest=
          pre++encodeLiteral l++(insideBits ls++rest) by simp [List.append_assoc]]
        exact literalOverflow pre (insideBits ls++rest) T p a sat l hb hp
    · have hj:l.zeroBasedName<a.length:=by omega
      have hb':∃ l∈ls,a.length≤l.zeroBasedName:=by
        obtain ⟨j,hj,hbad⟩:=hbad
        rcases List.mem_cons.mp hj with rfl|hmem
        · contradiction
        · exact ⟨j,hmem,hbad⟩
      let t:=3+(3*n+(3+n))
      let p':=if p=1∨a.length=n then 1 else 0
      have hp':p'<2:=by dsimp [p'];split <;> decide
      obtain ⟨u,h,k,huB,hu⟩:=ih (pre++encodeLiteral l) p' (sat || litTrue a l) hb' hp'
      refine ⟨t+u,h,k,?_,?_⟩
      · rw [hL,List.length_append];have ht:=literal_bound l;dsimp [t,n] at *;omega
      · rw [hL,run_add]
        rw [show pre++(encodeLiteral l++insideBits ls)++rest=
          pre++encodeLiteral l++(insideBits ls++rest) by simp [List.append_assoc]]
        rw [literalFit pre (insideBits ls++rest) T p a sat l hj hT hp]
        rw [show pre++encodeLiteral l++(insideBits ls++rest)=(pre++encodeLiteral l)++insideBits ls++rest by simp [List.append_assoc],
          show pre.length+(encodeLiteral l).length+1=(pre++encodeLiteral l).length+1 by simp]
        exact hu

#print axioms literalOverflow
#print axioms literalsOverflow
end ATG.PaperII.PCMVerifyOverflow
