import PaperIIPCMTablesCyclicLink
/-! Actual cyclic table chronology. Given actual body/grow phase
trajectories in the single finite native code (the separate physical
subroutines are implemented independently), the real external input
head forces exactly |X|+1 source evaluations, including i=0 and i=|X|.
No claimed external iteration count is read by the branch controller. -/
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMTablesCycleCount
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good)
open PCMNativePhaseList (Phase offset)
open PCMSearchPhase (cfg2)
open PCMCutoff (iter iter_add)
open PCMTablesCyclicLink
open PCMTablesEncoding (frame frames)

def outputAt (f:Word→Word) (prior:Word) (i:Nat):Word:=
  prior++frames ((List.range i).map (fun j=>f (List.replicate j true)))
theorem output_succ (f:Word→Word) (prior:Word) (i:Nat) :
    outputAt f prior (i+1)=outputAt f prior i++frame (f (List.replicate i true)) := by
  simp [outputAt,frames,List.range_succ,List.append_assoc]

theorem nonend (X:Word) (i:Nat) (hi:i<X.length) :
    inputSymbol X (i+1)≠3 := by
  have h:i+1≤X.length:=by omega
  simp [inputSymbol,h,bitNat]
  split <;> decide
theorem end_symbol (X:Word) : inputSymbol X (X.length+1)=3:=by simp [inputSymbol]

theorem fork_more (pre body grow tail:List Phase) (M:Bool) (X:Word)
    (T i k l:Nat) (A B:List Nat) (out:Word) (hi:i<X.length) (gA:Good A) (gB:Good B) :
    step .search (some (code (spec pre body grow tail))) X
      (cfg2 M T (branch pre body) (i+1) k l A B out)=
      cfg2 M T (branch pre body+1) (i+2) k l A B out := by
  have hh:i+1≤X.length+1:=by omega
  have ha:=nonend X i hi
  cases M
  · simpa [cfg2,ha,Nat.min_eq_right (show i+2≤X.length+1 by omega)] using
      fork_step pre body grow tail X T (i+1) k l A B out hh gA gB
  · simpa [cfg2,ha,Nat.min_eq_right (show i+2≤X.length+1 by omega)] using
      fork_step pre body grow tail X T (i+1) l k B A out hh gB gA

theorem fork_last (pre body grow tail:List Phase) (M:Bool) (X:Word)
    (T k l:Nat) (A B:List Nat) (out:Word) (gA:Good A) (gB:Good B) :
    step .search (some (code (spec pre body grow tail))) X
      (cfg2 M T (branch pre body) (X.length+1) k l A B out)=
      cfg2 M T (tailStart pre body grow) (X.length+1) k l A B out := by
  have hh:X.length+1≤X.length+1:=Nat.le_refl _
  have ha:=end_symbol X
  cases M
  · simpa [cfg2,ha] using fork_step pre body grow tail X T (X.length+1) k l A B out hh gA gB
  · simpa [cfg2,ha] using fork_step pre body grow tail X T (X.length+1) l k B A out hh gB gA

theorem jump (pre body grow tail:List Phase) (M:Bool) (X:Word)
    (T h k l:Nat) (A B:List Nat) (out:Word) (hh:h≤X.length+1) (gA:Good A) (gB:Good B) :
    step .search (some (code (spec pre body grow tail))) X
      (cfg2 M T (again pre body grow) h k l A B out)=
      cfg2 M T (offset pre) h k l A B out := by
  cases M
  · simpa [cfg2] using jump_step pre body grow tail X T h k l A B out hh gA gB
  · simpa [cfg2] using jump_step pre body grow tail X T h l k B A out hh gB gA

/-- Actual loop run, from genuine body and growth executions within the
same cyclic native transition table. The only branch conditions are the
input-symbol tests proved above. -/
theorem cycleCount (pre body grow tail:List Phase) (M:Bool) (X:Word)
    (T k l U V:Nat) (B:List Nat) (f:Word→Word) (prior:Word)
    (A C:Nat→List Nat) (gB:Good B)
    (gA:∀ i≤X.length,Good (A i)) (gC:∀ i≤X.length,Good (C i))
    (bodyRun:∀ i≤X.length,∃ t≤U,
      iter (step .search (some (code (spec pre body grow tail))) X)
        (cfg2 M T (offset pre) (i+1) k l (A i) B (outputAt f prior i)) t=
      cfg2 M T (branch pre body) (i+1) k l (C i) B (outputAt f prior (i+1)))
    (growRun:∀ i<X.length,∃ t≤V,
      iter (step .search (some (code (spec pre body grow tail))) X)
        (cfg2 M T (branch pre body+1) (i+2) k l (C i) B (outputAt f prior (i+1))) t=
      cfg2 M T (again pre body grow) (i+2) k l (A (i+1)) B (outputAt f prior (i+1))) :
    ∃ t≤X.length*(U+V+2)+U+1,
      iter (step .search (some (code (spec pre body grow tail))) X)
        (cfg2 M T (offset pre) 1 k l (A 0) B prior) t=
      cfg2 M T (tailStart pre body grow) (X.length+1) k l (C X.length) B
        (outputAt f prior (X.length+1)) := by
  let G:=step .search (some (code (spec pre body grow tail))) X
  let c0:=cfg2 M T (offset pre) 1 k l (A 0) B prior
  have aux:∀ j≤X.length,∃ t≤j*(U+V+2),iter G c0 t=
      cfg2 M T (offset pre) (j+1) k l (A j) B (outputAt f prior j):=by
    intro j hj
    induction j with
    | zero=>exact ⟨0,by simp,by simp [iter,c0,outputAt,frames]⟩
    | succ j ih=>
      obtain ⟨t,ht,hr⟩:=ih (by omega)
      obtain ⟨u,hu,huR⟩:=bodyRun j (by omega)
      obtain ⟨v,hv,hvR⟩:=growRun j (by omega)
      have hFork:=fork_more pre body grow tail M X T j k l (C j) B (outputAt f prior (j+1))
          (by omega) (gC j (by omega)) gB
      have hJump:=jump pre body grow tail M X T (j+2) k l (A (j+1)) B (outputAt f prior (j+1))
          (by omega) (gA (j+1) (by omega)) gB
      change iter G _ u=_ at huR
      change iter G _ v=_ at hvR
      change G _=_ at hFork hJump
      refine ⟨t+u+1+v+1,by rw [Nat.succ_mul];omega,?_⟩
      rw [iter,iter_add,iter,iter_add,hr,huR,hFork,hvR,hJump]
  obtain ⟨t,ht,hr⟩:=aux X.length (by omega)
  obtain ⟨u,hu,huR⟩:=bodyRun X.length (by omega)
  have hFork:=fork_last pre body grow tail M X T k l (C X.length) B (outputAt f prior (X.length+1)) (gC _ (by omega)) gB
  change iter G _ u=_ at huR
  change G _=_ at hFork
  refine ⟨t+u+1,by omega,?_⟩
  change iter G c0 _=_
  rw [iter,iter_add,hr,huR,hFork]
#print axioms output_succ
#print axioms nonend
#print axioms end_symbol
#print axioms fork_more
#print axioms fork_last
#print axioms jump
#print axioms cycleCount
end ATG.PaperII.PCMTablesCycleCount
