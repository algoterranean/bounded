import PaperIIPCMVerifyMonitor
import PaperINativeSATClauseRun
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

/-! Actual decoded SAT-token transitions, with a simultaneous physical
end-of-assignment marker observer and genuine immediate rejection
of the original SAT solver's carry state. -/
namespace ATG.PaperII.PCMVerifyTokens
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATToken
open PaperI.NativeSATTape
open PCMVerifyMonitor (gain gain_bound gain_idem markerTape marker_read marker_good)
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)
open PCMRight (set_same)
abbrev P:=PaperI.NativeSATCode.spec
abbrev M:=PCMVerifyMonitor.spec P 6
abbrev mc:=PCMDecisionTwin.cfg
abbrev md:=PCMVerifyMonitor.dest P 6
def run (F : Bits) (c : Config) (n : Nat) : Config :=
  iter (step .decision (some (PCMDecisionTwin.code M)) F) c n

theorem legal_live (s p : Nat) (hs:s<Q) (hn:s≠6) : md s p=2*s+p := by
  change PCMVerifyMonitor.dest P 6 s p=2*s+p
  unfold PCMVerifyMonitor.dest
  have hs':s<P.q:=hs
  rw [if_neg hn,if_neg (by omega : s≠P.q),if_neg (by omega : s≠P.q+1)]

theorem rawStep (F : Bits) (T s h k p : Nat) (A B : List Nat)
    (hs:s<Q) (hn:s≠6) (hp:p<2) (hw:A.getD k 0<3) (hv:B.getD k 0<3) :
    let r:=actionRaw s (inputSymbol F h) (A.getD k 0)
    step .decision (some (PCMDecisionTwin.code M)) F (mc T (2*s+p) h k k A B)=
      mc T (md r.dest (gain p (B.getD k 0))) (moveInput F.length h r.inputMove)
        (moveHead k r.workMove) (moveHead k r.workMove) (A.set k r.write) B := by
  intro r
  have he:=PCMVerifyMonitor.step_exact P 6 F T s h k p A B hs hn hp hw hv
  change step .decision (some (PCMDecisionTwin.code M)) F (mc T (2*s+p) h k k A B)=
    mc T (md (PaperI.NativeSATCode.action s (inputSymbol F h) (A.getD k 0)).dest (gain p (B.getD k 0)))
      (moveInput F.length h (PaperI.NativeSATCode.action s (inputSymbol F h) (A.getD k 0)).inputMove)
      (moveHead k (PaperI.NativeSATCode.action s (inputSymbol F h) (A.getD k 0)).workMove)
      (moveHead k (PaperI.NativeSATCode.action s (inputSymbol F h) (A.getD k 0)).workMove)
      (A.set k (PaperI.NativeSATCode.action s (inputSymbol F h) (A.getD k 0)).write) B at he
  rw [action_unclamped s _ _ hs (inputSymbol_bound _ _) hw] at he
  exact he

theorem readToken (F : Bits) (T m h k p : Nat) (A B : List Nat) (b c d : Nat)
    (hm:m<8) (hb:b<2) (hc:c<2) (hd:d<2) (hp:p<2) (hw:A.getD k 0<3) (hv:B.getD k 0<3)
    (h0:inputSymbol F h=b+1) (h1:inputSymbol F (h+1)=c+1)
    (h2:inputSymbol F (h+2)=d+1) (hF:h+2≤F.length) :
    run F (mc T (2*base m+p) h k k A B) 3=
      let r:=tokenFinish m (4*b+2*c+d) (A.getD k 0)
      mc T (md r.dest (gain p (B.getD k 0))) (moveInput F.length (h+2) r.inputMove)
        (moveHead k r.workMove) (moveHead k r.workMove) (A.set k r.write) B := by
  have hs0:base m<Q:=by unfold base Q;omega
  have hn0:base m≠6:=by unfold base;omega
  have hs1:first m b<Q:=by unfold first base Q;omega
  have hn1:first m b≠6:=by unfold first base;omega
  have hs2:second m (2*b+c)<Q:=by unfold second base Q;omega
  have hn2:second m (2*b+c)≠6:=by unfold second base;omega
  let g:=gain p (B.getD k 0)
  have hg:g<2:=gain_bound _ _
  have hgg:gain g (B.getD k 0)=g:=gain_idem _ _
  have e0:=rawStep F T (base m) h k p A B hs0 hn0 hp hw hv
  rw [h0,action_base m b _ hm hb] at e0
  simp only [legal_live _ _ hs1 hn1,set_same,moveInput,moveHead] at e0
  have e0':step .decision (some (PCMDecisionTwin.code M)) F (mc T (2*base m+p) h k k A B)=
      mc T (2*first m b+g) (h+1) k k A B:=by
    simpa [g,Nat.min_eq_right (show h+1≤F.length+1 by omega)] using e0
  have e1:=rawStep F T (first m b) (h+1) k g A B hs1 hn1 hg hw hv
  rw [h1,action_first m b c _ hm hb hc,hgg] at e1
  simp only [legal_live _ _ hs2 hn2,set_same,moveInput,moveHead] at e1
  have e1':step .decision (some (PCMDecisionTwin.code M)) F (mc T (2*first m b+g) (h+1) k k A B)=
      mc T (2*second m (2*b+c)+g) (h+2) k k A B:=by
    simpa [Nat.min_eq_right (show h+2≤F.length+1 by omega),Nat.add_assoc] using e1
  have e2:=rawStep F T (second m (2*b+c)) (h+2) k g A B hs2 hn2 hg hw hv
  rw [h2,action_second m (2*b+c) d _ hm (by omega) hd,hgg,show 2*(2*b+c)+d=4*b+2*c+d by omega] at e2
  unfold run
  simp only [iter]
  rw [e0',e1',e2]

theorem readTokenWord (pre rest : Bits) (T m k p : Nat) (A B : List Nat) (b c d : Bool)
    (hm:m<8) (hp:p<2) (hw:A.getD k 0<3) (hv:B.getD k 0<3) :
    let F:=pre++b::c::d::rest
    run F (mc T (2*base m+p) (pre.length+1) k k A B) 3=
      let r:=tokenFinish m (4*bitNat b+2*bitNat c+bitNat d) (A.getD k 0)
      mc T (md r.dest (gain p (B.getD k 0))) (moveInput F.length (pre.length+3) r.inputMove)
        (moveHead k r.workMove) (moveHead k r.workMove) (A.set k r.write) B := by
  dsimp only
  apply readToken _ _ _ _ _ _ _ _ _ _ _ hm (by cases b <;> decide) (by cases c <;> decide) (by cases d <;> decide) hp hw hv
  · exact inputSymbol_data pre (c::d::rest) b
  · have h:=inputSymbol_data (pre++[b]) (d::rest) c
    simpa [List.append_assoc,Nat.add_assoc] using h
  · have h:=inputSymbol_data (pre++[b,c]) rest d
    simpa [List.append_assoc,Nat.add_assoc] using h
  · simp;omega

/-- One actual name stroke moves both physical work heads one cell and
sets the observation bit using the genuine currently read marker. -/
theorem oneStroke (pre rest : Bits) (T m k p : Nat) (a : Bits) (B : List Nat)
    (hm:4≤m) (hm':m<8) (hp:p<2) (hB:Good B) :
    let F:=pre++tokenStroke++rest
    run F (mc T (2*base m+p) (pre.length+1) k k (tapeWord T a) B) 3=
      mc T (2*base m+gain p (B.getD k 0)) (pre.length+4) (k+1) (k+1) (tapeWord T a) B := by
  dsimp only
  have h:=readTokenWord pre rest T m k p (tapeWord T a) B true false false hm' hp (tape_good _ _ _) (read_good _ _ hB)
  have hle:pre.length+4≤(pre++tokenStroke++rest).length+1:=by simp [tokenStroke]
  have hs:base m<Q:=by unfold base Q;omega
  have hn:base m≠6:=by unfold base;omega
  simpa [tokenStroke,List.append_assoc,bitNat,tokenFinish,show ¬m<2 by omega,show ¬m<4 by omega,
    legal_live _ _ hs hn, moveInput,moveHead,Nat.min_eq_right hle,set_same,Nat.add_assoc] using h

#print axioms rawStep
#print axioms readToken
#print axioms oneStroke
end ATG.PaperII.PCMVerifyTokens
