import PaperIITraceChronology

/-! Exact link between a chronological emitter payload and the finite
native chronology. The row encoding is arbitrary here, so the same proof
applies to both physical kinds after their actual row-law proofs. -/
namespace ATG.PaperII.TracePayloadExact
open PaperI.Native PCMCutoff TraceChronology

theorem payload_shift (R : Nat→Word) (n : Nat) :
    payload R (n+1)=R 0++payload (fun j=>R (j+1)) n := by
  induction n with
  | zero=>simp [payload]
  | succ n ih=>
    change payload R (n+1)++R (n+1)=R 0++(payload (fun j=>R (j+1)) n++R (n+1))
    rw [ih,List.append_assoc]

theorem payload_makeChain (f : Config→Config) (c : Config) (L : Nat) (g : Config→Word) :
    payload (fun j=>g (iter f c j)) (L+1)=(makeChain f c L).flatMap g := by
  induction L generalizing c with
  | zero=>simp [payload,iter,makeChain]
  | succ L ih=>
    rw [payload_shift]
    simp only [iter,makeChain,List.flatMap_cons]
    congr 1
    have h:(fun j=>g (iter f c (j+1)))=(fun j=>g (iter f (f c) j)) := by
      funext j
      rw [iter_shift]
    change payload (fun j=>g (iter f c (j+1))) (L+1)=_
    rw [h,ih]

#print axioms payload_shift
#print axioms payload_makeChain
end ATG.PaperII.TracePayloadExact
