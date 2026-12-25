import PaperIIPCMVerifyTokens
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMVerifyWidth
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATToken PaperI.NativeSATTape PaperI.NativeSATLiteralRun
open PCMVerifyTokens (P M mc md run)
open PCMVerifyMonitor (gain gain_bound gain_idem markerTape marker_read marker_good)
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)
open PCMRight (set_same)

theorem run_add (F : Bits) (c : Config) (m n : Nat) :
    run F c (m+n)=run F (run F c m) n := by unfold run;exact iter_add _ _ _ _

def visits (B : List Nat) (k p : Nat) : Nat→Nat
  | 0=>p
  | n+1=>visits B (k+1) (gain p (B.getD k 0)) n

theorem visits_bound (B : List Nat) (k p n : Nat) (hp:p<2) : visits B k p n<2 := by
  induction n generalizing k p with
  | zero=>exact hp
  | succ n ih=>exact ih _ _ (gain_bound _ _)

theorem visits_iff (B : List Nat) (k p n : Nat) :
    visits B k p n=1 ↔ p=1 ∨ ∃ j<n,B.getD (k+j) 0=1 := by
  induction n generalizing k p with
  | zero=>simp [visits]
  | succ n ih=>
    rw [visits,ih,PCMVerifyMonitor.gain_iff]
    constructor
    · rintro ((hp|h)|⟨j,hj,h⟩)
      · exact Or.inl hp
      · exact Or.inr ⟨0,by omega,by simpa using h⟩
      · exact Or.inr ⟨j+1,by omega,by simpa [Nat.add_assoc,Nat.add_comm 1 j] using h⟩
    · rintro (hp|⟨j,hj,h⟩)
      · exact Or.inl (Or.inl hp)
      · cases j with
        | zero=>exact Or.inl (Or.inr (by simpa using h))
        | succ j=>exact Or.inr ⟨j,by omega,by simpa [Nat.add_assoc,Nat.add_comm 1 j] using h⟩

theorem marker_visits (T a k p n : Nat) (hk:k+n≤T+1) :
    visits (markerTape T a) k p n=1 ↔ p=1 ∨ (k≤a ∧ a<k+n) := by
  rw [visits_iff]
  constructor
  · rintro (hp|⟨j,hj,h⟩)
    · exact Or.inl hp
    · rw [marker_read _ _ _ (by omega)] at h
      split at h
      · rename_i hh
        exact Or.inr ⟨by omega,by omega⟩
      · contradiction
  · rintro (hp|⟨hk',ha⟩)
    · exact Or.inl hp
    · refine Or.inr ⟨a-k,by omega,?_⟩
      rw [marker_read _ _ _ (by omega),if_pos (by omega)]

/-- Actual unary name run traverses both real tapes exactly in lockstep.
The flag is the OR of marks at precisely the n visited source cells. -/
theorem strokeScan (pre rest : Bits) (T m k n p : Nat) (a : Bits) (B : List Nat)
    (hm:4≤m) (hm':m<8) (hp:p<2) (hB:Good B) :
    let F:=pre++(List.replicate n tokenStroke).flatten++rest
    run F (mc T (2*base m+p) (pre.length+1) k k (tapeWord T a) B) (3*n)=
      mc T (2*base m+visits B k p n) (pre.length+3*n+1)
        (k+n) (k+n) (tapeWord T a) B := by
  induction n generalizing pre k p with
  | zero=>simp [run,iter,visits]
  | succ n ih=>
    dsimp only
    rw [List.replicate_succ,List.flatten_cons]
    have he:pre++(tokenStroke++(List.replicate n tokenStroke).flatten)++rest=
      (pre++tokenStroke)++(List.replicate n tokenStroke).flatten++rest:=by simp [List.append_assoc]
    rw [he,show 3*(n+1)=3+3*n by omega,run_add]
    have hfirst:=PCMVerifyTokens.oneStroke pre ((List.replicate n tokenStroke).flatten++rest) T m k p a B hm hm' hp hB
    dsimp only at hfirst
    rw [←List.append_assoc] at hfirst
    rw [show (pre++tokenStroke++(List.replicate n tokenStroke).flatten++rest)=
        pre++tokenStroke++((List.replicate n tokenStroke).flatten++rest) by simp [List.append_assoc]]
    rw [←List.append_assoc,hfirst]
    have hh:=ih (pre++tokenStroke) (k+1) (gain p (B.getD k 0)) (gain_bound _ _)
    dsimp only at hh
    have hpos:(pre++tokenStroke).length+1=pre.length+4:=by simp [tokenStroke]
    rw [hpos] at hh
    rw [hh]
    simp [tokenStroke,visits]
    congr 1 <;> omega

theorem gain_zero (p : Nat) (hp:p<2) : gain p 0=p := by
  have h:p=0∨p=1:=by omega
  rcases h with rfl|rfl <;> decide

theorem signRead (pre rest : Bits) (T : Nat) (a : Bits) (B : List Nat) (sat pol : Bool) (p : Nat)
    (hp:p<2) (hB:Good B) :
    let F:=pre++(if pol then tokenPos else tokenNeg)++rest
    run F (mc T (2*base (clauseMode sat)+p) (pre.length+1) 0 0 (tapeWord T a) B) 3=
      mc T (2*base (literalMode sat pol)+gain p (B.getD 0 0)) (pre.length+4) 0 0 (tapeWord T a) B := by
  dsimp only
  have hm:clauseMode sat<8:=by cases sat <;> decide
  have h:=PCMVerifyTokens.readTokenWord pre rest T (clauseMode sat) 0 p (tapeWord T a) B false true (!pol)
    hm hp (tape_good _ _ _) (read_good _ _ hB)
  have hle:pre.length+4≤(pre++(if pol then tokenPos else tokenNeg)++rest).length+1:=by cases pol <;> simp [tokenPos,tokenNeg]
  cases sat <;> cases pol <;> simpa [clauseMode,literalMode,tokenPos,tokenNeg,tokenFinish,bitNat,
    moveInput,moveHead,List.append_assoc,Nat.add_assoc,Nat.min_eq_right hle,tape_origin,tapeWord,
    md,PCMVerifyMonitor.dest,P,PaperI.NativeSATCode.spec,Q] using h

theorem endReadFit (pre rest : Bits) (T j p : Nat) (a : Bits) (B : List Nat) (sat pol : Bool)
    (hj:j<a.length) (hp:p<2) (hB:Good B) :
    let F:=pre++tokenEnd++rest
    run F (mc T (2*base (literalMode sat pol)+p) (pre.length+1) (j+1) (j+1) (tapeWord T a) B) 3=
      mc T (2*rewindMode (sat || (a.getD j false==pol))+gain p (B.getD (j+1) 0))
        (pre.length+4) j j (tapeWord T a) B := by
  dsimp only
  have h:=PCMVerifyTokens.readTokenWord pre rest T (literalMode sat pol) (j+1) p (tapeWord T a) B true false true
    (literalMode_bounds sat pol).2 hp (tape_good _ _ _) (read_good _ _ hB)
  have hle:pre.length+4≤(pre++tokenEnd++rest).length+1:=by simp [tokenEnd]
  dsimp only at h
  have hx:4*bitNat true+2*bitNat false+bitNat true=5:=rfl
  have hb:=tape_bit T a j hj
  rw [hx,hb,end_token_action] at h
  have hs:(tapeWord T a).set (j+1) (digit (a.getD j false))=tapeWord T a:=by rw [←hb,set_same]
  dsimp only at h
  rw [hs] at h
  have hr:rewindMode (sat || (a.getD j false==pol))<Q:=by unfold rewindMode Q;split <;> decide
  have hn:rewindMode (sat || (a.getD j false==pol))≠6:=by unfold rewindMode;split <;> decide
  rw [PCMVerifyTokens.legal_live _ _ hr hn] at h
  simpa [tokenEnd,List.append_assoc,moveInput,moveHead,Nat.add_assoc,Nat.min_eq_right hle] using h

/-- A genuinely out-of-range variable reads blank on the first
assignment tape and immediately reaches the genuine rejecting terminal.
It cannot accept merely because it happened to visit the width mark. -/
theorem endReadOverflow (pre rest : Bits) (T j p : Nat) (a : Bits) (B : List Nat) (sat pol : Bool)
    (hj:a.length≤j) (hp:p<2) (hB:Good B) :
    let F:=pre++tokenEnd++rest
    run F (mc T (2*base (literalMode sat pol)+p) (pre.length+1) (j+1) (j+1) (tapeWord T a) B) 3=
      mc T (M.q+1) (pre.length+3) (j+1) (j+1) (tapeWord T a) B := by
  dsimp only
  have h:=PCMVerifyTokens.readTokenWord pre rest T (literalMode sat pol) (j+1) p (tapeWord T a) B true false true
    (literalMode_bounds sat pol).2 hp (tape_good _ _ _) (read_good _ _ hB)
  have hle:pre.length+3≤(pre++tokenEnd++rest).length+1:=by simp [tokenEnd]
  have hb:=tape_end T a j hj
  have hs:(tapeWord T a).set (j+1) 0=tapeWord T a:=by rw [←hb,set_same]
  dsimp only at h
  have hx:4*bitNat true+2*bitNat false+bitNat true=5:=rfl
  have ht:tokenFinish (literalMode sat pol) 5 0=hold no 0:=by cases sat <;> cases pol <;> rfl
  rw [hx,hb,ht] at h
  dsimp only [hold] at h
  rw [hs] at h
  simpa [tokenEnd,List.append_assoc,moveInput,moveHead,Nat.add_assoc,Nat.min_eq_right hle,
    no,md,PCMVerifyMonitor.dest,M,PCMVerifyMonitor.spec,P,PaperI.NativeSATCode.spec,Q] using h

#print axioms strokeScan
#print axioms marker_visits
#print axioms signRead
#print axioms endReadFit
#print axioms endReadOverflow
end ATG.PaperII.PCMVerifyWidth
