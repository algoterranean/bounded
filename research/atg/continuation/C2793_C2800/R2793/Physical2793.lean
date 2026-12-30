import PaperI
namespace R2793
open PaperI.Native
-- The original physical native trace includes the actual input-head row.
-- A fixed global teacher bit cap can therefore reject a candidate
-- simply because its input exceeds the cap, even when runtime is short.
theorem raw_length_paid {E F w raw : Bits} {t : Nat}
    (hf : unmark F=some raw)
    (hz : checkPackedTrace .decision E F t w=true) :
    raw.length≤w.length := by
  obtain ⟨R,Z,hg,he,_⟩ := (checkPacked_exact hf).mp hz
  rw [he,packTrace_length hg]
  let q:=codeQ (traceMachine .decision E)
  have hrow : raw.length ≤
      q+2+(raw.length+2)+(3*tapes .decision)*(t+1)+2*outWidth .decision t := by omega
  have hmul := Nat.mul_le_mul (show 1≤t+1 by omega) hrow
  simp only [Nat.one_mul] at hmul
  dsimp [q] at hmul
  omega
#print axioms raw_length_paid
end R2793
