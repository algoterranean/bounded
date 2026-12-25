import PaperIIPCMLiteralLearner

/-! Proof-erased runnable PCM checker. Its semantics agrees exactly with
the typed actual Events proof, but neither the noncomputable semantic
partial bound nor an oracle for it is anywhere in its computational
definitions. Only literal raw event certificates and bounded loops. -/
namespace ATG.PaperII.PCMExecutable
open PCMEnum PCMClocked PCMNativeCert PCMFiniteLog
open PCMClockedChecker PCMLiteralLearner
open PCMChecker (Payload queryInput)
open PCMCheckerWord (decodePayload)

def discover (r j m s : Nat) : Bool := decide (Event.conflict r j m ∈ logAt s)
def answer (r j s : Nat) : Option Nat := (logAt s).findSome? (readNumeric r j)
def enum (r s : Nat) : Bool := decide (Event.enumerated r ∈ logAt s)

def observed (r j s : Nat) : List Nat :=
  (List.range (s+1)).filter fun m => (List.range (s+1)).any fun t => discover r j m t
def known (r j s : Nat) : Option Nat := (List.range (s+1)).findSome? (answer r j)
def invalidAt (r s : Nat) : Bool :=
  (List.range (s+1)).any fun j =>
    match known r j s with
    | none => false
    | some B => decide (B < (observed r j s).length)
def flagged (r s : Nat) : Bool := (List.range (s+1)).any (invalidAt r)
def unresolved (r j s : Nat) : Bool := !(observed r j s).isEmpty && (known r j s).isNone
/-- Evaluate each recursive call once; the proof-level progressAux
duplicates the displayed call and is not used as executable code. -/
def progressFast (u : Nat → Bool) : Nat → Nat
  | 0 => 0
  | s+1 =>
    let p := progressFast u s
    if p < s then p else if u s then s else s+1

theorem progressFast_exact (u : Nat → Bool) (s : Nat) :
    progressFast u s = PCMFinite.progressAux u s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [progressFast,PCMFinite.progressAux,ih]

def progress (r s : Nat) : Nat := progressFast (fun j => unresolved r j s) s

def permit (S' : Nat → Nat → Bool) (r m : Nat) : Bool :=
  enum r m && !(flagged r m) && S' r m &&
    (List.range m).all fun t => !(S' r t) || decide (progress r t < progress r m)

theorem permit_exact (S' : Nat → Nat → Bool) (r m : Nat) :
    permit S' r m = PCMFinite.permit actualEvents S' r m := by
  unfold permit PCMFinite.permit progress PCMFinite.progress
  simp only [progressFast_exact]
  rfl

def checker (m : Nat) (F : Word) (p : Payload) : Bool :=
  let r := p.ordinal.length
  if unary p.ordinal then
    match memberBatch r m p.members with
    | none => false
    | some bs =>
      permit (fun _ j => bs[j]?.getD false) r m &&
      (decisionCert (specAt r).2.1 (queryInput m F p.baseCert) p.acceptance == some true) &&
      firstFail r m F p.failures
  else false

def R (m : Nat) (F w : Word) : Bool :=
  match decodePayload w with
  | none => false
  | some p => checker m F p

theorem checker_exact (m : Nat) (F : Word) (p : Payload) :
    checker m F p = PCMClockedChecker.checker actualEvents m F p := by
  unfold checker PCMClockedChecker.checker
  by_cases h : unary p.ordinal = true
  · simp only [h,if_true]
    cases hm : memberBatch p.ordinal.length m p.members <;> simp [permit_exact]
  · simp [h]

theorem R_exact (m : Nat) (F w : Word) : R m F w = actualR m F w := by
  unfold R actualR PCMClockedChecker.R
  cases h : decodePayload w <;> simp [checker_exact]

theorem R_sound (m : Nat) (F w : Word) (h : R m F w = true) :
    ∃ r c, PCMFinite.permit actualEvents S r m = true ∧ Q r m F c = true ∧
      ∀ j, j < r → V F (H j m) = false := actualR_sound m F w (by simpa [R_exact] using h)

theorem R_complete (r m : Nat) (F c : Word)
    (hperm : PCMFinite.permit actualEvents S r m = true)
    (hq : Q r m F c = true) (hf : ∀ j, j < r → V F (H j m) = false) :
    ∃ w, R m F w = true := by simpa [R_exact] using actualR_complete r m F c hperm hq hf

-- Both operations are compiled executable Lean code.
#eval (logAt 5).length
#eval R 0 [] []

#print axioms progressFast_exact
#print axioms permit_exact
#print axioms checker_exact
#print axioms R_exact
#print axioms R_sound
#print axioms R_complete
end ATG.PaperII.PCMExecutable
