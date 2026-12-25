import PaperIIDynamicPositive
/-! Amortized finite-list timing of the actual runtime verifier.
Physical rewinds are charged to prior unary stroke advances. -/
namespace ATG.PaperII.DynamicAmortized
open PaperI.Native ATG.PaperII.LiteralVerifier ATG.PaperII.DynamicVerifier
abbrev Bits := PaperI.Native.Bits

theorem step_amortized (a : Bits) (b : B) (x : Bool) (hb:bb a b) :
    stepCost a b x+(readBit a b x).s.n≤b.s.n+2 := by
  let c:=command (ctrl a b) x (ATG.PaperII.Comparator.symbol a b.s.n)
  have h:= (command_sim a b x hb).2
  change motionOK b.s.n (readBit a b x).s.n c.motion at h
  unfold motionOK at h
  change (if c.motion=2 then b.s.n+2 else 1)+(readBit a b x).s.n≤_
  rcases h with ⟨h,n⟩|⟨h,n⟩|⟨h,n⟩ <;>
    simp [h,n] <;> omega

theorem suffix_linear (a : Bits) (flen : Nat) (b : B) (r : Bits) (hb:bb a b) :
    suffixTime a flen b r≤2*r.length+b.s.n+flen+4 := by
  induction r generalizing b with
  | nil => simp [suffixTime]
  | cons x r ih =>
    have h1:=step_amortized a b x hb
    have h2:=ih (readBit a b x) (read_bound a b x hb)
    simp only [suffixTime,List.length_cons]
    omega

theorem verify_linear (a F : Bits) : verifyTime a F≤3*F.length+5 := by
  have h:=suffix_linear a F.length (initialB a) F (ATG.PaperII.LiteralVerifier.initial_bound a)
  change suffixTime a F.length (initialB a) F≤2*F.length+0+F.length+4 at h
  unfold verifyTime
  omega

/-- Genuine generated verifier runtime has constant linear overhead in
the queried raw word even if the generated assignment itself is long. -/
theorem positive_linear (a F : Bits) (t : Nat) :
    DynamicPositive.elapsed a F t≤4*t+3*F.length+12 := by
  unfold DynamicPositive.elapsed
  have h:=verify_linear a F
  omega

#print axioms step_amortized
#print axioms suffix_linear
#print axioms verify_linear
#print axioms positive_linear
end ATG.PaperII.DynamicAmortized
