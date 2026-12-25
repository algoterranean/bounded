import PaperINativeSATTape

/-! A genuine run over a unary variable name: each 100 token is
three physical native steps and moves exactly one assignment cell. -/
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace PaperI.NativeSATStroke
open PaperI.Native PaperI.NativeSATCode PaperI.NativeSATToken PaperI.NativeSATTape
open ATG.PaperII.PCMDecisionCounter
open ATG.PaperII.PCMRight (set_same)
open ATG.PaperII.PCMCutoff (iter iter_add)
open ATG.PaperII (tokenStroke)

theorem one_stroke (pre rest : Bits) (T m k : Nat) (a : Bits)
    (hm:4≤m) (hm':m<8) :
    let F:=pre++tokenStroke++rest
    iter (step .decision (some nativeCode) F)
      (cfg T (base m) (pre.length+1) k (tapeWord T a)) 3=
      cfg T (base m) (pre.length+4) (k+1) (tapeWord T a) := by
  dsimp only
  have h := read_token_word pre rest T m k (tapeWord T a) true false false hm' (tape_good _ _ _)
  have hle : pre.length+4≤(pre++tokenStroke++rest).length+1 := by simp [tokenStroke]
  simpa [tokenStroke,List.append_assoc,bitNat,tokenFinish,show ¬m<2 by omega,show ¬m<4 by omega,
    moveInput,moveHead,Nat.min_eq_right hle,set_same,Nat.add_assoc] using h

theorem strokes_length (n : Nat) :
    ((List.replicate n tokenStroke).flatten).length=3*n :=
  ATG.PaperII.RawParser.stroke_length n

theorem stroke_scan (pre rest : Bits) (T m k n : Nat) (a : Bits)
    (hm:4≤m) (hm':m<8) :
    let F:=pre++(List.replicate n tokenStroke).flatten++rest
    iter (step .decision (some nativeCode) F)
      (cfg T (base m) (pre.length+1) k (tapeWord T a)) (3*n)=
      cfg T (base m) (pre.length+3*n+1) (k+n) (tapeWord T a) := by
  induction n generalizing pre k with
  | zero=>simp [iter]
  | succ n ih=>
    dsimp only
    rw [List.replicate_succ,List.flatten_cons]
    have he : pre++(tokenStroke++(List.replicate n tokenStroke).flatten)++rest=
        (pre++tokenStroke)++(List.replicate n tokenStroke).flatten++rest := by simp [List.append_assoc]
    rw [he,show 3*(n+1)=3+3*n by omega,iter_add]
    have hfirst := one_stroke pre ((List.replicate n tokenStroke).flatten++rest) T m k a hm hm'
    dsimp only at hfirst
    rw [←List.append_assoc] at hfirst
    rw [show
      (pre++tokenStroke++(List.replicate n tokenStroke).flatten++rest)=
        pre++tokenStroke++((List.replicate n tokenStroke).flatten++rest) by simp [List.append_assoc]]
    rw [←List.append_assoc,hfirst]
    have hh := ih (pre++tokenStroke) (k+1)
    dsimp only at hh
    have hpos : (pre++tokenStroke).length+1=pre.length+4 := by simp [tokenStroke]
    rw [hpos] at hh
    rw [hh]
    simp [tokenStroke]
    congr 1 <;> omega

#print axioms one_stroke
#print axioms strokes_length
#print axioms stroke_scan
end PaperI.NativeSATStroke
