import GuardedDualCommonSeed
import GuardedPortfolioLower

/-! Actual checked output families in BOTH resource orientations, on the
same combined input. This is the native certificate-checking side of
the manuscript's finite joint avoidance problem. -/
namespace ATG.GuardedDualPrograms
open ATG.GuardedGateCompiler ATG.CoordinateResourcePrograms ATG.CanonicalStrings ATG.NonstandardStrings
open ATGPaperIIIModSyntax ATGPaperIIIModTheory
open scoped BigOperators
noncomputable section

def sideR (G : DualParams) (side : Bool) (n : Nat) := min (if side then G.rightN n else G.leftN n) (n+2)
def sideX (G : DualParams) (side : Bool) (n : Nat) (X : List Bool) :=
  sliceInput (if side then G.leftN n else 0) (if side then G.rightN n else G.leftN n) X

/-- Correct actual bounded MOD checker on each candidate's genuine
supplied output, in the selected field, with target-side input bits
and number metadata from the same carrier. No unverified value used. -/
def checkedTargetFamily (G : DualParams) (flip side : Bool) (m : Nat)
    (hp : 0<G.p) (hq : 0<G.q) (hm : 0<m) (w : DProgram) :
    Family (char G flip) (smallCap G flip) (fun n X (a : Nat) =>
      ModLocal m (sideR G side n) (sideX G side n X) (getS (runD G n X w)) ∧
      a<m ∧ rawBit (sideR G side n*m+a) (getS (runD G n X w))) := by
  classical
  let F := (programCompilerD G flip hp hq w).str
  let N : Nat→List Bool→Nat→Nat := fun n _ _=>sideR G side n
  let S : Nat→List Bool→Nat→List Bool :=
    fun n X j=>if j=0 then sideX G side n X else getS (runD G n X w)
  let A : NumF (char G flip) (smallCap G flip) N :=
    Family.static (fun n (z : Nat×Nat)=>z.2=sideR G side n)
  let U : Family (char G flip) (smallCap G flip) (fun n X i=>rawBit i (sideX G side n X)) :=
    sliceFamily _ _ (fun n=>if side then G.leftN n else 0)
      (fun n=>if side then G.rightN n else G.leftN n)
  let T : StrF (char G flip) (smallCap G flip) S :=
    (Family.choose (fun _ (z : Nat×Nat)=>decide (z.1=0))
      (U.reindex (fun _ (z : Nat×Nat)=>z.2))
      (F.reindex (fun _ (z : Nat×Nat)=>z.2))).congr (by
        intro n X hx z
        change (if decide (z.1=0) then _ else _) ↔ rawBit z.2 (S n X z.1)
        simp only [S,decide_eq_true_eq]
        split <;> simp_all)
  let L n := n+2+budgetD G n w
  have hL : Growth L := growth_add growth_base (budget_growthD G w)
  have hn : ∀ n X,X.length ≤ n+2 → ∀ j,N n X j≤L n := by
    intro n X hx j
    dsimp [N,L,sideR]
    have hh : min (if side then G.rightN n else G.leftN n) (n+2)≤n+2 := min_le_right _ _
    omega
  have hs : ∀ n X,X.length ≤ n+2 → ∀ j,Canon (S n X j) ∧ (S n X j).length≤L n := by
    intro n X hx j
    unfold S
    split
    · refine ⟨trim_canon _,?_⟩
      exact (sliceInput_bound _ _ X).trans (hx.trans (by dsimp [L];omega))
    · obtain ⟨hc,hb⟩ := bound_getS (run_boundD G n X hx w)
      exact ⟨hc,hb.trans (by dsimp [L];omega)⟩
  let E := evalF A T (modFormula m) L hL hn hs
  let E' := E.congr (fun n X hx _=>by
    change ATG.TwoSorted.Eval PaperI.NativeFormula.listModel (fun _=>sideR G side n)
      (fun j=>if j=0 then sideX G side n X else getS (runD G n X w)) (modFormula m) ↔ _
    exact modFormula_semantics m _ _ _ hm)
  exact (E'.reindex (fun _ (_a:Nat)=>())).both
    ((Family.static (fun _ a=>a<m)).both (F.reindex (fun n a=>sideR G side n*m+a)))

#print axioms checkedTargetFamily
end
end ATG.GuardedDualPrograms
