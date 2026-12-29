import ValuationBridge
import AdviceSameSolver
namespace G2444
open G2436 G2428 ATG.AdviceNative2431 ATG.C2438 ATG.C2430
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.PaperII PNP.TM PNP.Complexity
noncomputable section

/-- A physical direct tableau endpoint with an actual formed query term.
Only exact standard acceptance preservation of that emitted historical
clause word is supplied. The witness lift and projection are fixed
explicit physical formed terms already proved in this cycle. -/
structure PhysicalCook {n : Nat} (q : Term (n+2)) where
 k : Nat
 tm : TM k
 width : Polynomial
 time : Polynomial
 query : Term (n+1)
 width_paid : ∀ x w,evalTerm q (push w x)=1→w.size≤width.eval (rawTuple x).length
 lifts : ∀ x w,evalTerm q (push w x)=1 →
   RawParser.verify (evalTerm query x).bits (valuationWord tm width time x w++[true])=true
 projects : ∀ x (z : Nat),RawParser.verify (evalTerm query x).bits z.bits=true →
   evalTerm q (push (decodeBits ((z.bits.drop 1).take (width.eval (rawTuple x).length))) x)=1

/-- Actual native formed term closure on a represented tuple. -/
theorem formed_eval_rep (U : Ultrafilter Nat) {n} (t : Term n)
 (x : G2420.Env (fullG U) n) :
 (fullG U).rep (fun m=>evalTerm t (G2420.Env.at x m)) :=
 (fullHull U).term_rep t (fun j=>(x j).val) (fun j=>(x j).property)

/-- Exact fixed Cook Strict adapter: every query/lift/project is evaluated
by its real formed expression. No representation field is a hypothesis. -/
def strictFromPhysical (U : Ultrafilter Nat) {D : NativeSolverData U}
 {n} {q : Term (n+2)} (C : PhysicalCook q)
 (x : G2420.Env (fullG U) n) : G2420.Hull.Strict (fullG U) (sameSolver U D) where
 test m v w := evalTerm q (push w (push v (G2420.Env.at x m)))=1
 query m v := evalTerm C.query (push v (G2420.Env.at x m))
 queryRep v := by
   have h:=formed_eval_rep U C.query (G2420.push v x)
   simpa only [G2420.push_at] using h
 lift m v w := evalTerm (valuationTerm C.tm C.width C.time) (push w (push v (G2420.Env.at x m)))
 liftRep v w := by
   have h:=formed_eval_rep U (valuationTerm C.tm C.width C.time) (G2420.push w (G2420.push v x))
   simpa only [G2420.push_at] using h
 project m v w := evalTerm (projectTerm (certClock C.width)) (push w (push v (G2420.Env.at x m)))
 projectRep v w := by
   have h:=formed_eval_rep U (projectTerm (certClock C.width)) (G2420.push w (G2420.push v x))
   simpa only [G2420.push_at] using h
 lift_correct m v w h := by
   let a:=push v (G2420.Env.at x m)
   change RawParser.verify (evalTerm C.query a).bits
     (evalTerm (valuationTerm C.tm C.width C.time) (push w a)).bits=true
   have hw:=C.width_paid a w h
   rw [valuationLift_word C.tm C.width C.time a w hw,markedWord_bits]
   exact C.lifts a w h
 project_correct m v w h := by
   let a:=push v (G2420.Env.at x m)
   change RawParser.verify (evalTerm C.query a).bits w.bits=true at h
   change evalTerm q (push (evalTerm (projectTerm (certClock C.width)) (push w a)) a)=1
   rw [projectTerm_exact,←G2428.size_bits,certClock_exact]
   exact C.projects a w h

/-- Precisely the standard native physical clause producer and semantic
acceptance preservation needed for FixedCook. All represented maps,
arithmetic, syntax and induction are now consequences. -/
theorem fixedCook_of_physical (U : Ultrafilter Nat) (D : NativeSolverData U)
 (build : ∀ {n : Nat} (W : Term (n+1)) (q : Term (n+2)),
    (∀ x w,evalTerm q (push w x)=1→w<evalTerm W x) → Nonempty (PhysicalCook q)) :
 G2436.FixedCook (fullG U) (sameSolver U D) := by
 intro n W q hw x
 obtain ⟨C⟩:=build W q hw
 exact ⟨strictFromPhysical U C x,fun _ _ _=>Iff.rfl⟩

#print axioms strictFromPhysical
#print axioms fixedCook_of_physical
end
end G2444
