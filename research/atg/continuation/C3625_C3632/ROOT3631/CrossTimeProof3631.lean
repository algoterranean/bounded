import NoGuardProof3622
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms
noncomputable section
set_option maxHeartbeats 4000000

-- [a',T',T,F,D,E].  The only needed additional hypothesis is T=T'.
def atTPrime3622:Sub 5 6:=![.var 0,.var 1,.var 3,.var 4,.var 5]
def zeroAtT3622:Sub 5 6:=![z,.var 2,.var 3,.var 4,.var 5]
def zeroAtTPrime3622:Sub 5 6:=![z,.var 1,.var 3,.var 4,.var 5]
def BPrime3622 (dec:PaidTraceRep3582):Form 6:=embedOpen (openSub atTPrime3622 (paidBaselineAtom3590 dec))
def BZeroT3622 (dec:PaidTraceRep3582):Form 6:=embedOpen (openSub zeroAtT3622 (paidBaselineAtom3590 dec))
def BZeroPrime3622 (dec:PaidTraceRep3582):Form 6:=embedOpen (openSub zeroAtTPrime3622 (paidBaselineAtom3590 dec))
def timeEq3622:Form 6:=.eq (.var 2) (.var 1)
def aZero6_3622:Form 6:=.eq (.var 0) z

-- Equality replacement uses one explicitly bound time slot, never a
-- semantic replacement of arbitrary evaluator output.
def timeTemplate3622 (dec:PaidTraceRep3582):Form 7:=
  embedOpen (openSub ![z,.var 0,.var 4,.var 5,.var 6] (paidBaselineAtom3590 dec))

theorem timeTemplate_instances3622 (dec:PaidTraceRep3582):
    instanceOf (timeTemplate3622 dec) (.var 2)=BZeroT3622 dec∧
    instanceOf (timeTemplate3622 dec) (.var 1)=BZeroPrime3622 dec:=by
  unfold instanceOf timeTemplate3622 BZeroT3622 BZeroPrime3622
  simp only [open_embed_sub3622,open_comp3622]
  constructor <;> congr 2 <;> funext j <;> fin_cases j <;>
    first | rfl | exact sub_zero3622 _

theorem sameTime_prime_derives3622 (dec:PaidTraceRep3582):
    Derives [] (.imp (BPrime3622 dec) (.imp (BZeroPrime3622 dec) aZero6_3622)):=by
  have h:=Derives.sub atTPrime3622 (sameTime_no_derives3622 dec)
  simp only [List.map_nil,subst,B3622,BZero3622,aZero3622,open_embed_sub3622,open_comp3622] at h
  have he:subComp3622 baseZeroA3622 atTPrime3622=zeroAtTPrime3622:=by
    funext j;fin_cases j <;> first | rfl | exact sub_zero3622 _
  rw [he,sub_zero3622] at h
  exact h

theorem crossTime_no_derives3622 (dec:PaidTraceRep3582):
    Derives [] (.imp timeEq3622 (.imp (BZeroT3622 dec) (.imp (BPrime3622 dec) aZero6_3622))):=by
  apply Derives.impI
  apply Derives.impI
  apply Derives.impI
  let Γ:List (Form 6):=[BPrime3622 dec,BZeroT3622 dec,timeEq3622]
  have he:Derives Γ timeEq3622:=Derives.hyp (by simp [Γ])
  have hb:Derives Γ (BZeroT3622 dec):=Derives.hyp (by simp [Γ])
  have hp:Derives Γ (BPrime3622 dec):=Derives.hyp (by simp [Γ])
  obtain ⟨hT,hP⟩:=timeTemplate_instances3622 dec
  have ht:Derives Γ (instanceOf (timeTemplate3622 dec) (.var 2)):=by rw [hT];exact hb
  have hz:Derives Γ (instanceOf (timeTemplate3622 dec) (.var 1)):=
    Derives.eqReplace (timeTemplate3622 dec) (.var 2) (.var 1) he ht
  rw [hP] at hz
  have hs:Derives Γ (.imp (BPrime3622 dec) (.imp (BZeroPrime3622 dec) aZero6_3622)):=
    Derives.weak (by simp) (sameTime_prime_derives3622 dec)
  exact Derives.impE (Derives.impE hs hp) hz

#print axioms timeTemplate_instances3622
#print axioms sameTime_prime_derives3622
#print axioms crossTime_no_derives3622
end
end G3510
