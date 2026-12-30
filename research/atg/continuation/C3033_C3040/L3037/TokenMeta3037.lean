import LivePhysical3029
import PaperINativeSATToken
namespace ATG.PAResearch.L2781
open ATG.PaperII.NativeStateSix2949
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATToken
set_option maxHeartbeats 3000000

-- Actual first/second token bits preserve tape, advance input, hold work.
theorem tokenFirstMeta3037(m d w:Nat)(hm:m<8)(hd:d<2)(hw:w<3):
    liveDest3029 (base m) (d+1) w=first m d∧
      liveActions3029 (base m) (d+1) w=[w,0,0,0,0,2,1,1,1,1,1]:=by
  have hs:base m<Q:=by unfold base Q;omega
  have he:=action_unclamped (base m) (d+1) w hs (by omega) hw
  rw [action_base m d w hm hd] at he
  unfold liveDest3029 liveActions3029 ATG.PaperII.PCMDecisionCounter.row
  change (action (base m) (d+1) w).dest=first m d∧
    [(action (base m) (d+1) w).write,0,0,0,0,(action (base m) (d+1) w).inputMove,
      (action (base m) (d+1) w).workMove,1,1,1,1]=_
  rw [he]
  exact ⟨rfl,rfl⟩

theorem tokenSecondMeta3037(m d e w:Nat)(hm:m<8)(hd:d<2)(he:e<2)(hw:w<3):
    liveDest3029 (first m d) (e+1) w=second m (2*d+e)∧
      liveActions3029 (first m d) (e+1) w=[w,0,0,0,0,2,1,1,1,1,1]:=by
  have hs:first m d<Q:=by unfold first base Q;omega
  have ha:=action_unclamped (first m d) (e+1) w hs (by omega) hw
  rw [action_first m d e w hm hd he] at ha
  unfold liveDest3029 liveActions3029 ATG.PaperII.PCMDecisionCounter.row
  change (action (first m d) (e+1) w).dest=second m (2*d+e)∧
    [(action (first m d) (e+1) w).write,0,0,0,0,(action (first m d) (e+1) w).inputMove,
      (action (first m d) (e+1) w).workMove,1,1,1,1]=_
  rw [ha]
  exact ⟨rfl,rfl⟩

theorem tokenThirdMeta3037(m de f w:Nat)(hm:m<8)(hde:de<4)(hf:f<2)(hw:w<3):
    liveDest3029 (second m de) (f+1) w=(tokenFinish m (2*de+f) w).dest∧
      liveActions3029 (second m de) (f+1) w=
      [w,0,0,0,0,(tokenFinish m (2*de+f) w).inputMove,(tokenFinish m (2*de+f) w).workMove,1,1,1,1]:=by
  have hs:second m de<Q:=by unfold second base Q;omega
  have ha:=action_unclamped (second m de) (f+1) w hs (by omega) hw
  rw [action_second m de f w hm hde hf] at ha
  unfold liveDest3029 liveActions3029 ATG.PaperII.PCMDecisionCounter.row
  change (action (second m de) (f+1) w).dest=_∧
    [(action (second m de) (f+1) w).write,0,0,0,0,(action (second m de) (f+1) w).inputMove,
      (action (second m de) (f+1) w).workMove,1,1,1,1]=_
  rw [ha]
  have hwrite:(tokenFinish m (2*de+f) w).write=w:=by
    unfold tokenFinish
    repeat' first | split | rfl
  rw [hwrite]
  exact ⟨rfl,rfl⟩

#print axioms tokenFirstMeta3037
#print axioms tokenSecondMeta3037
#print axioms tokenThirdMeta3037
end ATG.PAResearch.L2781
