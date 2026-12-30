import PaidClockContext2470
import ActualClean2471

namespace ATG.PaperII.PaidClock2470
open PaperI.Native PNP.TM PNP.Complexity
open CanonicalClockNative (U)
noncomputable section

/-- One actual ordinary repeat machine, preserving the complete auxiliary
raw context. No implementation hypotheses remain. -/
theorem actual_context_clock :
    ∃ n,∃ M:TM n,∃ p:PNP.Complexity.Polynomial,
      ∀ b d:Nat,∀ x:Word,1≤b→
      ∃ u,u≤(b^d+1)*(PNP.Complexity.Polynomial.eval p (2*(b+b^d+d+x.length)+9)+1) ∧
        let c:=steps M (initConfig M (ctxState b 0 d x)) u
        c.state=.halted .accept ∧ Tape.TapeEquiv c.tape (initTape (ctxState b (b^d) d x)) :=
  actual_context_clock_of_clean ATG.PaperII.SearchShadow2463.nativeClean2471

/-- Exact ordinary paid-clock counter without auxiliary context. -/
theorem actual_paid_clock :
    ∃ n,∃ M:TM n,∃ p:PNP.Complexity.Polynomial,∀ b d:Nat,1≤b→
      ∃ k,k≤(b^d+1)*(PNP.Complexity.Polynomial.eval p (2*(b+b^d+d)+7)+1) ∧
        let c:=steps M (initConfig M (clockState b 0 d)) k
        c.state=.halted .accept ∧ Tape.TapeEquiv c.tape (initTape (clockState b (b^d) d)) :=
  actual_paid_clock_of_clean ATG.PaperII.SearchShadow2463.nativeClean2471

#print axioms actual_context_clock
#print axioms actual_paid_clock
end
end ATG.PaperII.PaidClock2470
