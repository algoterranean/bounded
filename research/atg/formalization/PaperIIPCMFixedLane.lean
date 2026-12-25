import PaperIIPCMNativeComplete

/-! Retain the actual ordinal of the literal negative certificate.
A fixed-r lane checks the very same decoded certificate and all the
original checks of R, additionally validating the actual chosen ordinal.
No independent positive/negative label or out-of-band ordinal is trusted. -/
namespace ATG.PaperII.PCMFixedLane
open PaperI.Native PCMClockedChecker PCMCheckerWord PCMPayload
open PCMChecker

def RLane (r m : Nat) (F w : Word) : Bool :=
  match decodePayload w with
  | none=>false
  | some p=>(p.ordinal.length==r) && PCMExecutable.checker m F p

theorem lane_iff (r m : Nat) (F w : Word) :
    RLane r m F w=true ↔ PCMExecutable.R m F w=true ∧
      ∃ p,decodePayload w=some p ∧ p.ordinal.length=r := by
  unfold RLane PCMExecutable.R
  cases h:decodePayload w with
  | none=>simp
  | some p=>
    constructor
    · intro hh
      obtain ⟨hl,hc⟩:=Bool.and_eq_true_iff.mp hh
      exact ⟨hc,p,rfl,beq_iff_eq.mp hl⟩
    · rintro ⟨hc,q,hq,hl⟩
      have hq':p=q:=Option.some.inj hq
      subst q
      exact Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr hl,hc⟩

theorem lane_sound (r m : Nat) (F w : Word) (h:RLane r m F w=true) :
    PCMExecutable.R m F w=true :=
  ((lane_iff _ _ _ _).mp h).1

theorem makeCert_lane (r m : Nat) (F base : Word)
    (hp:PCMExecutable.permit S r m=true)
    (hq:Q r m F base=true)
    (hf:∀ j,j<r→V F (H j m)=false) :
    RLane r m F (makeCert r m F base)=true := by
  apply (lane_iff _ _ _ _).mpr
  exact ⟨makeCert_correct r m F base hp hq hf,makePayload r m F base,
    decodePayload_complete _,by simp [makePayload]⟩

theorem payload_ordinal_unique (r s m : Nat) (F w : Word)
    (hr:RLane r m F w=true) (hs:RLane s m F w=true) : r=s := by
  obtain ⟨_,p,hp,hr'⟩:=(lane_iff _ _ _ _).mp hr
  obtain ⟨_,q,hq,hs'⟩:=(lane_iff _ _ _ _).mp hs
  rw [hp] at hq
  cases Option.some.inj hq
  exact hr'.symm.trans hs'

#print axioms lane_iff
#print axioms lane_sound
#print axioms makeCert_lane
#print axioms payload_ordinal_unique
end ATG.PaperII.PCMFixedLane
