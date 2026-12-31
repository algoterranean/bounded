import DeferredSyntax3622
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms
noncomputable section
set_option maxHeartbeats 4000000

def D6_3622 (dec:PaidTraceRep3582):Form 6:=embedOpen (paidDeferredAtom3582 dec)
def B6_3622 (dec:PaidTraceRep3582):Form 6:=embedOpen (liftedB6_3622 dec)
def W6_3622 (dec:PaidTraceRep3582):Form 6:=embedOpen (rawW6_3622 dec)
def C6_3622 (dec:PaidTraceRep3582):Form 6:=.and (embedOpen (raw06_3622 dec)) (embedOpen (canonRest6_3622 dec))
def R6_3622 (dec:PaidTraceRep3582):Form 6:=embedOpen (raw06_3622 dec)
def K6_3622:Form 6:=embedOpen time6_3622

theorem deferred_form3622 (dec:PaidTraceRep3582):
    D6_3622 dec=.and (.and (C6_3622 dec) (W6_3622 dec)) K6_3622:=by
  unfold D6_3622 C6_3622 W6_3622 K6_3622
  rw [deferred_shape3622]
  rfl

theorem lifted_form3622 (dec:PaidTraceRep3582):
    B6_3622 dec=.and (.and (C6_3622 dec) (R6_3622 dec)) K6_3622:=by
  unfold B6_3622 C6_3622 R6_3622 K6_3622
  rw [liftedB_shape3622]
  rfl

theorem deferred_base_derives3622 (dec:PaidTraceRep3582):
    Derives [] (.imp (D6_3622 dec) (B6_3622 dec)):=by
  apply Derives.impI
  have hd:Derives [D6_3622 dec] (D6_3622 dec):=Derives.hyp (by simp)
  have hd':Derives [D6_3622 dec] (.and (.and (C6_3622 dec) (W6_3622 dec)) K6_3622):=by
    simpa only [deferred_form3622] using hd
  have hc:=Derives.andL (Derives.andL hd')
  have hr:Derives [D6_3622 dec] (R6_3622 dec):=Derives.andL hc
  rw [lifted_form3622]
  exact Derives.andI (Derives.andI hc hr) (Derives.andR hd')

theorem deferred_rawW_derives3622 (dec:PaidTraceRep3582):
    Derives [] (.imp (D6_3622 dec) (W6_3622 dec)):=by
  apply Derives.impI
  have hd:Derives [D6_3622 dec] (D6_3622 dec):=Derives.hyp (by simp)
  have hd':Derives [D6_3622 dec] (.and (.and (C6_3622 dec) (W6_3622 dec)) K6_3622):=by
    simpa only [deferred_form3622] using hd
  exact Derives.andR (Derives.andL hd')

theorem base_rawW_derives3622 (dec:PaidTraceRep3582):
    Derives [] (.imp (.and (B6_3622 dec) (W6_3622 dec)) (D6_3622 dec)):=by
  apply Derives.impI
  have hb:Derives [.and (B6_3622 dec) (W6_3622 dec)] (.and (B6_3622 dec) (W6_3622 dec)):=
    Derives.hyp (by simp)
  have hc:Derives [.and (B6_3622 dec) (W6_3622 dec)]
      (.and (.and (C6_3622 dec) (R6_3622 dec)) K6_3622):=by
    simpa only [lifted_form3622] using Derives.andL hb
  rw [deferred_form3622]
  exact Derives.andI (Derives.andI (Derives.andL (Derives.andL hc)) (Derives.andR hb)) (Derives.andR hc)

-- Exact bare logical equivalence: the remaining proof obligation is
-- just the conditional real challenge sign test, not the assembly of B.
theorem deferred_split_raw_derives3622 (dec:PaidTraceRep3582):
    Derives [] (.and
      (.imp (D6_3622 dec) (.and (B6_3622 dec) (W6_3622 dec)))
      (.imp (.and (B6_3622 dec) (W6_3622 dec)) (D6_3622 dec))):=by
  apply Derives.andI
  · apply Derives.impI
    have hd:Derives [D6_3622 dec] (D6_3622 dec):=Derives.hyp (by simp)
    have h1:Derives [D6_3622 dec] (.imp (D6_3622 dec) (B6_3622 dec)):=
      Derives.weak (by simp) (deferred_base_derives3622 dec)
    have h2:Derives [D6_3622 dec] (.imp (D6_3622 dec) (W6_3622 dec)):=
      Derives.weak (by simp) (deferred_rawW_derives3622 dec)
    exact Derives.andI (Derives.impE h1 hd) (Derives.impE h2 hd)
  · exact base_rawW_derives3622 dec

#print axioms deferred_form3622
#print axioms lifted_form3622
#print axioms deferred_base_derives3622
#print axioms deferred_rawW_derives3622
#print axioms base_rawW_derives3622
#print axioms deferred_split_raw_derives3622
end
end G3510
