import DeferredProof3622
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms
noncomputable section
set_option maxHeartbeats 4000000

-- The sole remaining real-sign/actual Val check, conditional on B.
def guard6_3622:Form 6:=
  .or (.eq (.var 3) z)
      (.or (.not (.eq (.var 1) z))
        (.not (embedOpen (openSub ![.var 0,.var 3] valAtom3598))))
def conditionalSign3622 (dec:PaidTraceRep3582):Form 6:=
  .imp (B6_3622 dec) (.and (.imp (W6_3622 dec) guard6_3622) (.imp guard6_3622 (W6_3622 dec)))

theorem paidCheck_form3622 (dec:PaidTraceRep3582):
    embedOpen (paidCheckAtom3606 dec)=.and (B6_3622 dec) guard6_3622:=rfl

-- Actual bare derivation from a proof of exactly the conditional
-- changed-w real sign law; no semantic completeness invoked.
theorem checkLaw_from_sign3622 (dec:PaidTraceRep3582)(h:Derives [] (conditionalSign3622 dec)):
    Derives [] (embedOpen (checkLaw3606 dec)):=by
  change Derives [] (.and (.imp (D6_3622 dec) (embedOpen (paidCheckAtom3606 dec)))
    (.imp (embedOpen (paidCheckAtom3606 dec)) (D6_3622 dec)))
  rw [paidCheck_form3622]
  apply Derives.andI
  · apply Derives.impI
    let Γ:List (Form 6):=[D6_3622 dec]
    have hd:Derives Γ (D6_3622 dec):=Derives.hyp (by simp [Γ])
    have h1:Derives Γ (.imp (D6_3622 dec) (B6_3622 dec)):=
      Derives.weak (by simp) (deferred_base_derives3622 dec)
    have h2:Derives Γ (.imp (D6_3622 dec) (W6_3622 dec)):=
      Derives.weak (by simp) (deferred_rawW_derives3622 dec)
    have hs:Derives Γ (conditionalSign3622 dec):=Derives.weak (by simp) h
    have hB:=Derives.impE h1 hd
    have hW:=Derives.impE h2 hd
    exact Derives.andI hB (Derives.impE (Derives.andL (Derives.impE hs hB)) hW)
  · apply Derives.impI
    let Γ:List (Form 6):=[.and (B6_3622 dec) guard6_3622]
    have hc:Derives Γ (.and (B6_3622 dec) guard6_3622):=Derives.hyp (by simp [Γ])
    have hB:=Derives.andL hc
    have hG:=Derives.andR hc
    have hs:Derives Γ (conditionalSign3622 dec):=Derives.weak (by simp) h
    have hW:=Derives.impE (Derives.andR (Derives.impE hs hB)) hG
    have h1:Derives Γ (.imp (.and (B6_3622 dec) (W6_3622 dec)) (D6_3622 dec)):=
      Derives.weak (by simp) (base_rawW_derives3622 dec)
    exact Derives.impE h1 (Derives.andI hB hW)

-- In the other direction, the final check-law itself forces the
-- conditional real sign law by the very same literal factorization.
theorem sign_from_checkLaw3622 (dec:PaidTraceRep3582)(h:Derives [] (embedOpen (checkLaw3606 dec))):
    Derives [] (conditionalSign3622 dec):=by
  have h':Derives [] (.and (.imp (D6_3622 dec) (.and (B6_3622 dec) guard6_3622))
      (.imp (.and (B6_3622 dec) guard6_3622) (D6_3622 dec))):=by
    simpa only [checkLaw3606,iffF,embedOpen,paidCheck_form3622] using h
  apply Derives.impI
  apply Derives.andI
  · apply Derives.impI
    let Γ:List (Form 6):=[W6_3622 dec,B6_3622 dec]
    have hW:Derives Γ (W6_3622 dec):=Derives.hyp (by simp [Γ])
    have hB:Derives Γ (B6_3622 dec):=Derives.hyp (by simp [Γ])
    have h1:Derives Γ (.imp (.and (B6_3622 dec) (W6_3622 dec)) (D6_3622 dec)):=
      Derives.weak (by simp) (base_rawW_derives3622 dec)
    have h2:Derives Γ (.imp (D6_3622 dec) (.and (B6_3622 dec) guard6_3622)):=
      Derives.weak (by simp) (Derives.andL h')
    exact Derives.andR (Derives.impE h2 (Derives.impE h1 (Derives.andI hB hW)))
  · apply Derives.impI
    let Γ:List (Form 6):=[guard6_3622,B6_3622 dec]
    have hG:Derives Γ guard6_3622:=Derives.hyp (by simp [Γ])
    have hB:Derives Γ (B6_3622 dec):=Derives.hyp (by simp [Γ])
    have h1:Derives Γ (.imp (.and (B6_3622 dec) guard6_3622) (D6_3622 dec)):=
      Derives.weak (by simp) (Derives.andR h')
    have h2:Derives Γ (.imp (D6_3622 dec) (W6_3622 dec)):=
      Derives.weak (by simp) (deferred_rawW_derives3622 dec)
    exact Derives.impE h2 (Derives.impE h1 (Derives.andI hB hG))

theorem actual_check_proof_iff3622 (dec:PaidTraceRep3582):
    Derives [] (embedOpen (checkLaw3606 dec))↔Derives [] (conditionalSign3622 dec):=
  ⟨sign_from_checkLaw3622 dec,checkLaw_from_sign3622 dec⟩

#print axioms paidCheck_form3622
#print axioms checkLaw_from_sign3622
#print axioms sign_from_checkLaw3622
#print axioms actual_check_proof_iff3622
end
end G3510
