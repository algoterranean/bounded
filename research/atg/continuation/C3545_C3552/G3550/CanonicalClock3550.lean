import CanonicalGame3542
import TraceDecode3542

namespace G3510
open ATG.TwoSorted ATG.StandardV0 ATG.BinaryPVConcreteBridge
open ATG.NonstandardStrings ATG.CanonicalStrings ATG.BinaryPVCut
open PaperI.Native PaperI.RankFormula PaperI.NativeFormula PaperI.TerminalFormula
open PaperI.ActualDecisionSyntax PaperI.StandardClocked PaperI.AdviceGrant
open PaperI.TransitionProof
noncomputable section
set_option maxHeartbeats 3500000

-- Deterministic explicit witness picked by the archived packedClock_exists
-- proof. Only clipped multiplication is computed, never b^d.
def exactClock (b t d:Nat):Bits:=
  packClock t d (((List.range (d+1)).map (PaperI.capped b t)).map (oneHot (t+1)))

theorem exactClock_correct (b t d:Nat)(hb:1≤b)(ht:1≤t)(hp:t≤b^d):
    checkPackedClock b t d (exactClock b t d)=true:=by
  let vs:= (List.range (d+1)).map (PaperI.capped b t)
  let W:=vs.map (oneHot (t+1))
  have hv:∀i,i≤d→vs.getD i 0=PaperI.capped b t i:=by
    intro i hi
    simp [vs,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega:i<d+1)]
  have hg:(clockCodec t d).good W:=by
    unfold clockCodec
    rw [listCodec_good]
    constructor
    · simp [W,vs]
    · intro w hw
      obtain ⟨a,ha,he⟩:=List.mem_map.mp hw
      rw [←he]
      exact oneHot_length _ _
  have hd:decodeList (decodeHot (t+1)) W=some vs:=by
    apply decodeList_map
    intro a ha
    obtain ⟨i,_,he⟩:=List.mem_map.mp ha
    have hh:=PaperI.capped_eq b t i hb ht
    have hm:=Nat.min_le_left t (b^i)
    exact decodeHot_exact.mpr ⟨by omega,rfl⟩
  have hc:PaperI.ClockCert b t d (fun i=>vs.getD i 0):=by
    constructor
    · change vs.getD 0 0=1
      rw [hv _ (by omega)]
      rfl
    constructor
    · intro i hi
      change vs.getD (i+1) 0=min t (b*vs.getD i 0)
      rw [hv _ (by omega),hv _ (by omega)]
      rfl
    · change vs.getD d 0=t
      rw [hv _ (by omega)]
      exact (PaperI.capped_clock_iff b t d hb ht).mpr hp
  have hu:unpackClock t d (packClock t d W)=some W:=by
    simp [unpackClock,packClock,unmark_mark,((clockCodec t d).exact_decode _ _).mpr ⟨hg,rfl⟩]
  change checkPackedClock b t d (packClock t d W)=true
  simp [checkPackedClock,hu,hd,(checkClockVals_exact _ _ _ _).mpr ⟨by simp [vs],hc⟩]

def clockWord (b t d:Nat):Nat:=decodeBits (exactClock b t d)
theorem clockWord_bits (b t d:Nat):(clockWord b t d).bits=exactClock b t d:=by
  apply decode_canon_bits
  unfold exactClock packClock
  exact marked_canon _

theorem clockWord_size (b t d:Nat)(hb:1≤b)(ht:1≤t)(hp:t≤b^d):
    (clockWord b t d).size=(d+1)*(t+1)+1:=by
  rw [←Nat.size_eq_bits_len,clockWord_bits]
  exact packedClock_length (exactClock_correct b t d hb ht hp)

-- Given an actually accepted original clock, the deterministic producer
-- returns another actual accepted clock with precisely the same bound.
theorem clock_replace (n t d:Nat)(K:stdCanonical.Str)(ht:1≤t)
    (h:Eval stdCanonical (clockNums stdCanonical n t d) (fun _=>K) clockFormula):
    Eval stdCanonical (clockNums stdCanonical n t d)
      (fun _=>stdStr (clockWord (n+2) t d)) clockFormula:=by
  have hpow:=packedClock_sound (by omega:1≤n+2) ht ((std_clock_eval n t d K).mp h)
  apply (std_clock_eval n t d (stdStr (clockWord (n+2) t d))).mpr
  change checkPackedClock (n+2) t d (clockWord (n+2) t d).bits=true
  rw [clockWord_bits]
  exact exactClock_correct _ _ _ (by omega) ht hpow

#print axioms exactClock_correct
#print axioms clockWord_bits
#print axioms clockWord_size
#print axioms clock_replace
end
end G3510
