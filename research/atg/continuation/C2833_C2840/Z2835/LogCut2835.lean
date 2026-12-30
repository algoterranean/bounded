import LogDepth2835
import LengthCut2803
namespace Z2835
open ATG.PaperII Z2819 Z2827 Filter Set

theorem log_cut_failure (prime:Word→Bool)(C:FieldChecker)
    (F z:Nat→Word)(base:Nat→Nat)(U:Ultrafilter Nat)
    (hU:(U:Filter Nat)≤atTop)(hb:∀m,1≤base m)
    (hF:Z2803.LengthCut List.length base U F)
    (hz:Z2803.LengthCut List.length base U z)
    (yes:{m|Mlog prime C (F m) (z m)=true}∈U)
    (hard:∀m w,w.length≤base m^m→MlogMinus prime C (F m) w=false):
    (Z2803.LengthCut List.length base U F ∧
      ∃ w,Z2803.LengthCut List.length base U w∧
        {m|Mlog prime C (F m) (w m)=true}∈U)∧
    (∀ w,Z2803.LengthCut List.length base U w→
        {m|MlogMinus prime C (F m) (w m)=true}∉U):=by
  refine ⟨⟨hF,⟨z,hz,yes⟩⟩,?_⟩
  intro w hw
  exact Z2803.cut_failure List.length base U hU hb
      (fun m p=>MlogMinus prime C (F m) p=true)
      (fun m p hp ht=>by dsimp at ht;rw [hard m p hp] at ht;contradiction) w hw

-- Stronger simultaneous omission includes all cap functions pointwise
-- below the actual distinct-variable logarithmic-minus-one cap.
theorem smaller_cap_omits (prime:Word→Bool)(C:FieldChecker)(F:Nat→Word)
    (base:Nat→Nat)(U:Ultrafilter Nat)(hU:(U:Filter Nat)≤atTop)(hb:∀m,1≤base m)
    (hard:∀m w,w.length≤base m^m→MlogMinus prime C (F m) w=false)
    (caps:Nat→CNF→Nat)(hle:∀m f,caps m f≤minusCap f)
    (w:Nat→Word)(hw:Z2803.LengthCut List.length base U w):
    {m|capChecker prime C (caps m) (F m) (w m)=true}∉U:=by
  exact Z2803.cut_failure List.length base U hU hb
      (fun m p=>capChecker prime C (caps m) (F m) p=true)
      (fun m p hp ht=>by
        have hh := capChecker_mono prime C (caps m) minusCap (hle m) (F m) p ht
        change MlogMinus prime C (F m) p=true at hh
        rw [hard m p hp] at hh
        contradiction) w hw
#print axioms log_cut_failure
#print axioms smaller_cap_omits
end Z2835
