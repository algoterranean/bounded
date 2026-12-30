import PrefixObject2689
import PrefixGuard2689

/-! Literal combined leaf-counterexample and all-zero query path.
The path is an actual represented table of literal edge queries; all
queries meet an isolated suffix. No arbitrary adaptive algorithm claim. -/
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
open FeasibleLowerBounds.Internal.Word Word.Bootstrap Word.Bootstrap.Jerabek
open FeasibleLowerBounds.Internal.Oliveira
open FirstOrder FirstOrder.Language

namespace R2697
open R2689

abbrev Fourteen : List Sort2 := .str :: .str :: .str :: .str :: Ten
abbrev Fifteen : List Sort2 := .str :: Fourteen

def pBase : Sub Ten Fourteen := Sub.lift (fun i => .there (.there (.there (.there i))))
def qBase : Sub Eleven Fifteen :=
  Sub.pushS (.svar .here) (Sub.lift (fun i => .there (.there (.there (.there (.there i))))))

def pH : LFPStrTerm Fourteen := .svar .here
def pW : LFPStrTerm Fourteen := .svar (.there .here)
def pL : LFPStrTerm Fourteen := .svar (.there (.there .here))
def pR : LFPStrTerm Fourteen := .svar (.there (.there (.there .here)))
def pM : LFPStrTerm Fourteen := .svar (.there (.there (.there (.there .here))))
def pN : LFPStrTerm Fourteen := .svar (.there (.there (.there (.there (.there .here)))))

def pGuard : Sub Seven Fourteen :=
  Sub.pushS pM (Sub.pushS pN (Sub.pushS pH (Sub.pushS pH
    (Sub.pushS pW (Sub.pushS pL (Sub.pushS pR Sub.empty))))))

def liftP : Sub Fourteen Fifteen := Sub.lift (fun i => .there i)
def qGuard : Sub Seven Fifteen :=
  Sub.pushS (liftP.strT pM) (Sub.pushS (liftP.strT pN) (Sub.pushS (.svar .here)
    (Sub.pushS (liftP.strT pH) (Sub.pushS (liftP.strT pW)
      (Sub.pushS (liftP.strT pL) (Sub.pushS (liftP.strT pR) Sub.empty))))))

def guardedPremise (ℓ N : ℕ) : OpenFormula Fourteen :=
  .and (pBase.propT (prefixPremise ℓ N))
    (pGuard.propT (Graph.allBelow hTerm guardAt))

def guardedMismatch (k : ℕ) : OpenFormula Fifteen :=
  .and (qBase.propT (prefixMismatch k))
    (qGuard.propT (Graph.allBelow hTerm zeroAt))

def guardedSentence (ℓ k N : ℕ) := lower (guardedPremise ℓ N) (guardedMismatch k)

variable (B : VPVModel.{0}) (ρ : Context B Fourteen) (G : B.Str)
local notation "E" => B.toLFPInterp

def oldEnv (ρ : Context B Fourteen) : Context B Inputs.Args :=
  ⟨fun i => ρ (.there (.there (.there (.there (.there i)))))⟩

def oldPrefix (ρ : Context B Fourteen) : Context B Ten :=
  ScopedEnv.cons (pM.eval E ρ) (oldEnv B ρ)

def guardEnv (ρ : Context B Fourteen) (G : B.Str) : Context B Seven :=
  ScopedEnv.cons (pM.eval E ρ) (ScopedEnv.cons (pN.eval E ρ) (ScopedEnv.cons G
    (ScopedEnv.cons (pH.eval E ρ) (ScopedEnv.cons (pW.eval E ρ)
      (ScopedEnv.cons (pL.eval E ρ) (Count.on B (pR.eval E ρ)))))))

theorem pBase_match : pBase.Matches E ρ (oldPrefix B ρ) := by
  constructor <;> intro i <;> cases i <;> rfl

theorem qBase_match : qBase.Matches E (ScopedEnv.cons G ρ) (ScopedEnv.cons G (oldPrefix B ρ)) := by
  have h : (Sub.lift (fun i => .there (.there (.there (.there (.there i))))) : Sub Ten Fifteen).Matches
      E (ScopedEnv.cons G ρ) (oldPrefix B ρ) := by
    constructor <;> intro i <;> cases i <;> rfl
  exact h.pushS (.svar .here)

theorem pGuard_match : pGuard.Matches E ρ (guardEnv B ρ (pH.eval E ρ)) := by
  exact (((((((Sub.empty_match B ρ).pushS pR).pushS pL).pushS pW).pushS pH).pushS pH).pushS pN).pushS pM

theorem qGuard_match : qGuard.Matches E (ScopedEnv.cons G ρ) (guardEnv B ρ G) := by
  have h : liftP.Matches E (ScopedEnv.cons G ρ) ρ := ⟨fun _ => rfl,fun _ => rfl⟩
  have h0 := Sub.empty_match B (show Context B Fifteen from ScopedEnv.cons G ρ)
  have a := (((((((h0.pushS (liftP.strT pR)).pushS (liftP.strT pL)).pushS (liftP.strT pW)).pushS (liftP.strT pH)).pushS (.svar .here)).pushS (liftP.strT pN)).pushS (liftP.strT pM))
  -- The substituted terms use only original parameter words; graph slot is actual G.
  simp only [h.evalS] at a
  exact a

/-- The required off-prefix guard does not inspect the graph word. -/
theorem guard_independent (G' : B.Str) :
    (Graph.allBelow hTerm guardAt).Realize E (guardEnv B ρ G) ↔
      (Graph.allBelow hTerm guardAt).Realize E (guardEnv B ρ G') := by
  rw [Graph.allBelow_iff,Graph.allBelow_iff]
  rfl

theorem guarded_proof (ℓ : ℕ) : ∃ N, Bound (guardedSentence ℓ (max 2 ℓ+1) N) := by
  obtain ⟨N,h⟩ := prefix_lower ℓ
  refine ⟨N,finish (derive _ _ (by simp [Fourteen,Ten,Inputs.Args]) ?_)⟩
  intro B ρ hp
  have hp1 := (pBase_match B ρ).realize (prefixPremise ℓ N)
  have hg1 := (pGuard_match B ρ).realize (Graph.allBelow hTerm guardAt)
  have hp' : (prefixPremise ℓ N).Realize B.toLFPInterp (oldPrefix B ρ) := hp1.mp hp.1
  have hg' : (Graph.allBelow hTerm guardAt).Realize B.toLFPInterp (guardEnv B ρ (pH.eval B.toLFPInterp ρ)) :=
    hg1.mp hp.2
  obtain ⟨hn,hm,hv,hs⟩ := (prefixPremise_iff B (oldEnv B ρ) (pM.eval B.toLFPInterp ρ) ℓ N).mp hp'
  obtain ⟨G,hG⟩ := h B _ _ _ hn hm hv hs
  have hmis := (prefixMismatch_iff B (oldEnv B ρ) (pM.eval B.toLFPInterp ρ) G _).mpr hG
  have hguard := (guard_independent B ρ (pH.eval B.toLFPInterp ρ) G).mp hg'
  have hzero := guard_realize B (guardEnv B ρ G) hguard
  refine ⟨G,?_⟩
  exact ⟨((qBase_match B ρ G).realize _).mpr hmis,((qGuard_match B ρ G).realize _).mpr hzero⟩

#print axioms pBase_match
#print axioms qBase_match
#print axioms pGuard_match
#print axioms qGuard_match
#print axioms guard_independent
#print axioms guarded_proof

end R2697
