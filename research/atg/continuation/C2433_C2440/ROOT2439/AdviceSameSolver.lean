import AdviceLiteralSAT

/-! Use one and the same concrete physical solver and full representation
model for both ordinary literal SAT and the Sigma1 induction argument.
No separate abstract Solver equivalence remains. The numeric zero is
outside the marked input sentence, and has the explicit malformed-query
rejection rule in the auxiliary checker interface. -/
namespace ATG.AdviceNative2431
open ATG.TwoSorted ATG.StandardV0
open PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.TransitionProof
open PaperI.OrdinaryVerifier ATG.BinaryPVLiteralGrammar Filter ATG.PaperII
noncomputable section
set_option maxHeartbeats 1500000

def nativeTerminal {U : Ultrafilter Nat} (D : NativeSolverData U) (m f z : Nat) (v : Bool) : Prop :=
  if f=0 then z=0 ∧ v=false
  else ∃ t q b n : Nat, Eval listModel (dynamicEnv q b n t)
    (traceStrings (D.code.val m).bits z.bits f.bits) (firstRecord v)

theorem nativeTerminal_unique {U : Ultrafilter Nat} (D : NativeSolverData U)
    (m f z z' : Nat) (v v' : Bool) :
    nativeTerminal D m f z v → nativeTerminal D m f z' v' → v=v' := by
  unfold nativeTerminal
  by_cases h : f=0
  · simp only [h,if_true]; exact fun a b => a.2.trans b.2.symm
  · simp only [h,if_false]
    rintro ⟨t,q,b,n,ht⟩ ⟨t',q',b',n',ht'⟩
    exact (standard_firstRecord_functional ht ht').2

theorem empty_raw_reject (a : Nat) : RawParser.verify [] a.bits = false := by
  have hp : RawParser.parse [] = none := by decide
  simp [RawParser.verify,hp]

def sameSolver (U : Ultrafilter Nat) (D : NativeSolverData U) :
    G2420.Hull.Solver (G2428.fullG U) where
  terminal := nativeTerminal D
  val := fun f w => RawParser.verify f.bits w.bits=true
  unique := nativeTerminal_unique D
  total := by
    intro f
    let F : SR U := f
    by_cases hn : ∀ᶠ m in (U : Filter Nat), F.val m ≠ 0
    · obtain ⟨v,t,q,b,n,Z,W,htr,hcl,hval⟩ := D.physical F hn
      refine ⟨Z,v,?_,hval⟩
      exact (hn.and htr).mono (fun m h => by
        show nativeTerminal D m (F.val m) (Z.val m) v
        unfold nativeTerminal
        rw [if_neg h.1]
        exact ⟨t.val m,q.val m,b.val m,n.val m,h.2⟩)
    · let H := G2428.fullG U
      have hz : ∀ᶠ m in (U : Filter Nat), F.val m = 0 := by
        simpa using Ultrafilter.eventually_not.mpr hn
      refine ⟨H.zero,false,?_,?_⟩
      · exact hz.mono (fun m h => by
          show nativeTerminal D m (F.val m) 0 false
          simp [nativeTerminal,h])
      · constructor
        · intro h; contradiction
        · rintro ⟨w,hw⟩
          have hfalse : ∀ᶠ m in (U : Filter Nat), False :=
            (hz.and hw).mono (fun m h => by
              have hv := h.2
              change RawParser.verify (F.val m).bits (w.val m).bits=true at hv
              rw [h.1,Nat.zero_bits,empty_raw_reject] at hv
              exact Bool.false_ne_true hv)
          exact (Filter.eventually_const.mp hfalse).elim

theorem U2_literal_same_solver (U : Ultrafilter Nat) (D : NativeSolverData U)
    (C : G2436.FixedCook (G2428.fullG U) (sameSolver U D)) :
    ¬ATG.SevenNativeTheory2423.ProvableWith ATG.SevenNativeTheory2423.S2PlusExtra
      (ATG.BinaryPVFOL.Form.not (closed OrdinaryTDecFormula)) :=
  U2_literal_with_physical_and_cook U D C

#print axioms nativeTerminal_unique
#print axioms empty_raw_reject
#print axioms sameSolver
#print axioms U2_literal_same_solver
end
end ATG.AdviceNative2431
