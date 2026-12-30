import OrdinaryCompiler2438

/-! Actual formed concatenation loop. The output is A2438.markNum of
the complete row stream; a fixed bit-length cap per row proves that
the ordinary notation-recursion cap never truncates any stage.
This is a physical bitstring renderer in the actual formed PV grammar,
not merely an output-size statement. -/
namespace ATG.PaperII.FormedConcat2445
open ATG.C2438 ATG.C2430
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration
open ATG.BinaryPVProof ATG.BinaryPVCut
noncomputable section

def rowStream (R : Nat → List Bool) : Nat → List Bool
  | 0 => []
  | i+1 => rowStream R i ++ R i

theorem rowStream_length (R : Nat → List Bool) (B : Nat)
    (h : ∀ j, (R j).length ≤ B) (i : Nat) :
    (rowStream R i).length ≤ i*B := by
  induction i with
  | zero => simp [rowStream]
  | succ i ih =>
    simp only [rowStream,List.length_append,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add ih (h i)

def concatStep {n : Nat} (r : Code (n+1)) : Code (n+2) :=
  .compose (appendT (.var 0) (.app r (fun j => .var j.succ)))

def concatStage {n : Nat} (r : Code (n+1)) (x : Args n) (i : Nat) : Nat :=
  stage (.compose one) (concatStep r) x i

theorem concatStage_exact {n : Nat} (r : Code (n+1)) (x : Args n)
    (R : Nat → List Bool) (hr : ∀ j, evalCode r (push j x) = markNum (R j))
    (i : Nat) : concatStage r x i = markNum (rowStream R i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change evalTerm (appendT (.var 0) (.app r (fun j=>.var j.succ))) (stepArgs (concatStage r x i) i x)=_
    apply appendT_exact
    · exact ih
    · have he : (fun j=>evalTerm (.var j.succ : Term (n+2)) (stepArgs (concatStage r x i) i x)) = push i x := by
        funext j
        rfl
      change evalCode r _ = _
      rw [he,hr]

def concatBound {n : Nat} (bound : Term n) : Code (n+1) :=
  .compose (mul two (sh (mulClock (.var 0) (ATG.BinaryPVFOL.weaken bound)) one))

theorem concatBound_exact {n : Nat} (bound : Term n) (x : Args n) (c : Nat) :
    evalCode (concatBound bound) (push c x) =
      2*2^(c.size*(evalTerm bound x).size) := by
  change 2*2^((evalTerm (mulClock (.var 0) (ATG.BinaryPVFOL.weaken bound)) (push c x)).size*Nat.size 1)=_
  rw [mulClock_exact,eval_weaken,Nat.size_one,Nat.mul_one]
  rfl

def concatTerm {n : Nat} (r : Code (n+1)) (clock bound : Term n) : Term n :=
  .app (iterCode (.compose one) (concatStep r) (concatBound bound))
    (Fin.cases clock Term.var)

/-- One actual formed Code computes the entire marked stream whenever
    row outputs have a uniform per-row bound. No arbitrary native
    representation interface is assumed; both r and clock are formed syntax. -/
theorem concatTerm_exact {n : Nat} (r : Code (n+1)) (clock bound : Term n)
    (x : Args n) (R : Nat → List Bool)
    (hr : ∀ j, evalCode r (push j x) = markNum (R j))
    (hb : ∀ j, (R j).length ≤ (evalTerm bound x).size) :
    evalTerm (concatTerm r clock bound) x =
      markNum (rowStream R (evalTerm clock x).size) := by
  change evalCode (iterCode (.compose one) (concatStep r) (concatBound bound))
    (fun j=>evalTerm (Fin.cases clock Term.var j) x)=_
  have he : (fun j=>evalTerm (Fin.cases clock Term.var j) x)=push (evalTerm clock x) x := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [he,iter_eval]
  · exact concatStage_exact r x R hr _
  · intro c
    change concatStage r x c.size ≤ evalCode (concatBound bound) (push c x)
    rw [concatStage_exact r x R hr,concatBound_exact]
    have hL := rowStream_length R _ hb c.size
    have hm : markNum (rowStream R c.size) < 2^(markNum (rowStream R c.size)).size :=
      Nat.lt_size_self _
    rw [markSize] at hm
    exact hm.le.trans (by
      rw [show 2*2^(c.size*(evalTerm bound x).size)=2^(c.size*(evalTerm bound x).size+1) by
        rw [pow_succ];ac_rfl]
      exact Nat.pow_le_pow_right (by decide) (by omega))

#print axioms rowStream_length
#print axioms concatStage_exact
#print axioms concatBound_exact
#print axioms concatTerm_exact
end
end ATG.PaperII.FormedConcat2445
