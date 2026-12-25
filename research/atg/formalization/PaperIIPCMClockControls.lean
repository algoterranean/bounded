import PaperIIPCMClockSplice

/-! Native finite controls exercise parity swaps, genuine three-work
writes, acceptance at the old inclusive cutoff and later timeout. -/
namespace ATG.PaperII.PCMClockControls
open PaperI.Native PCMClockSplice PCMPolynomialClock

def delay (k : Nat) (hk:0<k) : PCMClockSplice.Source where
  q := k
  action s _ _ _ _ := ⟨s+1,1,s%3,2,(s+1)%3,2,(s+2)%3,2,0,1,0,1⟩
  pos := hk
  legal := by
    intro s a w v x hs ha hw hv hx
    simp; omega

def timerControl (d : Nat) (F : ATG.PaperII.Word) (T : Nat) : Nat × Nat × Nat :=
  let c:=trun d F T (elapsed (F.length+2) d)
  let A:=c.workCells.getD (d%2) []
  let B:=c.workCells.getD ((d+1)%2) []
  (A.count 1,B.count 1,c.inputHead)

def sourceControl (k : Nat) (hk:0<k) (d : Nat) (F : ATG.PaperII.Word) (T : Nat) :
    Bool × Bool :=
  let P:=delay k hk
  let t:=(F.length+2)^d
  let old:=srun P F T t
  let wrapped:=wrun P d F T (elapsed (F.length+2) d+t+1)
  (old.state==P.q,wrapped.state==(PCMClockSplice.spec P d).q)

#eval timerControl 0 [] 8
#eval timerControl 1 [true] 16
#eval timerControl 2 [false] 32
#eval timerControl 3 [] 32
#eval sourceControl 5 (by decide) 2 [] 64
#eval sourceControl 4 (by decide) 2 [] 64
#eval sourceControl 8 (by decide) 3 [] 128
#eval sourceControl 9 (by decide) 3 [] 128

end ATG.PaperII.PCMClockControls
