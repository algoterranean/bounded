import ComposeSyntax3622
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms
open ATG.BinaryPVInheritedInduction (closeAll)
noncomputable section
set_option maxHeartbeats 4000000

def B3622 (dec:PaidTraceRep3582):Form 5:=embedOpen (paidBaselineAtom3590 dec)
def BZero3622 (dec:PaidTraceRep3582):Form 5:=embedOpen (openSub baseZeroA3622 (paidBaselineAtom3590 dec))
def rawB3622 (dec:PaidTraceRep3582):Form 5:=embedOpen (rawBase3622 dec)
def rawZ3622 (dec:PaidTraceRep3582):Form 5:=embedOpen (rawZero3622 dec)
def aZero3622:Form 5:=.eq (.var 0) z

theorem raw_from_B3622 (dec:PaidTraceRep3582):Derives [B3622 dec] (rawB3622 dec):=by
  obtain ⟨r,t,h⟩:=paidBaseline_shape3622 dec
  have hb:Derives [B3622 dec] (B3622 dec):=Derives.hyp (by simp)
  have hh:Derives [B3622 dec] (.and (.and
      (.and (rawB3622 dec) (.and (.imp (rawZ3622 dec) aZero3622) (embedOpen r)))
      (rawB3622 dec)) (embedOpen t)):=by
    simpa only [B3622,h,embedOpen] using hb
  exact Derives.andR (Derives.andL hh)

theorem guard_from_B3622 (dec:PaidTraceRep3582):
    Derives [B3622 dec] (.imp (rawZ3622 dec) aZero3622):=by
  obtain ⟨r,t,h⟩:=paidBaseline_shape3622 dec
  have hb:Derives [B3622 dec] (B3622 dec):=Derives.hyp (by simp)
  have hh:Derives [B3622 dec] (.and (.and
      (.and (rawB3622 dec) (.and (.imp (rawZ3622 dec) aZero3622) (embedOpen r)))
      (rawB3622 dec)) (embedOpen t)):=by
    simpa only [B3622,h,embedOpen] using hb
  exact Derives.andL (Derives.andR (Derives.andL (Derives.andL hh)))

theorem rawZ_from_BZero3622 (dec:PaidTraceRep3582):
    Derives [BZero3622 dec] (rawZ3622 dec):=by
  have h:=Derives.sub baseZeroA3622 (raw_from_B3622 dec)
  simpa only [B3622,BZero3622,rawB3622,rawZ3622,List.map_cons,List.map_nil,
    open_embed_sub3622,rawZero_sub3622] using h

-- Genuine bare derivation, no hypotheses from UOpen and no Ax beyond
-- ordinary logical rules.  At the SAME paid time, zero is the unique
-- possible assignment if the canonical zero-baseline succeeds.
theorem sameTime_no_derives3622 (dec:PaidTraceRep3582):
    Derives [] (.imp (B3622 dec) (.imp (BZero3622 dec) aZero3622)):=by
  apply Derives.impI
  apply Derives.impI
  have h1:Derives [BZero3622 dec,B3622 dec] (.imp (rawZ3622 dec) aZero3622):=
    Derives.weak (by intro q hq;exact List.mem_cons_of_mem _ hq) (guard_from_B3622 dec)
  have h2:Derives [BZero3622 dec,B3622 dec] (rawZ3622 dec):=
    Derives.weak (by intro q hq;rw [List.mem_singleton] at hq;subst q;simp) (rawZ_from_BZero3622 dec)
  exact Derives.impE h1 h2

theorem close_derives3622 : ∀{n:Nat}(p:Form n),Derives [] p→Derives [] (closeAll p)
  | 0,p,h=>h
  | n+1,p,h=>close_derives3622 (.all p) (Derives.allI h)

theorem closed_sameTime_no_derives3622 (dec:PaidTraceRep3582):
    Derives [] (closeAll (.imp (B3622 dec) (.imp (BZero3622 dec) aZero3622))):=
  close_derives3622 _ (sameTime_no_derives3622 dec)

-- Explicit existential actual decoder, no arbitrary hypothetical FP alias.
theorem actual_sameTime_no_derives3622:
    ∃dec:PaidTraceRep3582,
      Derives [] (closeAll (.imp (B3622 dec) (.imp (BZero3622 dec) aZero3622))) :=by
  obtain ⟨dec⟩:=actualPaidTraceRep3590
  exact ⟨dec,closed_sameTime_no_derives3622 dec⟩

#print axioms raw_from_B3622
#print axioms guard_from_B3622
#print axioms rawZ_from_BZero3622
#print axioms sameTime_no_derives3622
#print axioms close_derives3622
#print axioms closed_sameTime_no_derives3622
#print axioms actual_sameTime_no_derives3622
end
end G3510
