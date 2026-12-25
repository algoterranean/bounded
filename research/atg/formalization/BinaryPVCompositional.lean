import BinaryPVDefiningAxioms

/-! Ordinary compositional interpretation of the formed function symbols
on the actual binary cut. The previously checked coordinate term
evaluation is exactly recursive application in that same structure. -/
namespace ATG.BinaryPVCompositional
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section
set_option maxHeartbeats 900000

theorem cutTerm_var {n:Nat}(j:Fin n)(x:BArgs n):cutTerm (.var j) x=x j:=by
  apply Subtype.ext
  exact rep_exact _

theorem cutTerm_app {m n:Nat}(f:Code n)(t:Fin n→Term m)(x:BArgs m):
    cutTerm (.app f t) x=cutCode f (fun j=>cutTerm (t j) x):=by
  let xr:Fin m→Nat→Nat:=fun j=>rep (x j).val
  have hx:∀ j,Retained (xr j):=fun j=>retained_rep (x j)
  have he:x=fun j=>ofRetained (xr j) (hx j):=env_represent x
  let yr:Fin n→Nat→Nat:=fun j i=>evalTerm (t j) (fun k=>xr k i)
  have hy:∀ j,Retained (yr j):=fun j=>term_good (t j) xr hx
  have ht:(fun j=>cutTerm (t j) x)=(fun j=>ofRetained (yr j) (hy j)):=by
    funext j
    apply Subtype.ext
    rw [he,cutTerm_seq]
    rfl
  apply Subtype.ext
  rw [he,cutTerm_seq,←he,ht,cutCode_seq]
  rfl

def oneB:BNum:=ofRetained (fun _=>1) (retained_const 1)

theorem zeroB_source : zeroB=cutCode .zero Fin.elim0:=by
  apply Subtype.ext
  rfl

theorem halfB_source (y:BNum):halfB y=cutCode .msp ![y,oneB]:=by
  let f:=rep y.val
  have hf:Retained f:=retained_rep y
  let g:Nat→Nat:=fun _=>1
  have hg:Retained g:=retained_const 1
  let env:Fin 2→Nat→Nat:=![f,g]
  have henv:∀ j,Retained (env j):=by
    intro j
    cases j using Fin.cases
    · exact hf
    · rename_i k
      have hk:k=0:=Fin.eq_zero k
      subst k;exact hg
  have hey:y=ofRetained f hf:=Subtype.ext (rep_exact _).symm
  have hE:![y,oneB]=(fun j=>ofRetained (env j) (henv j)):=by
    funext j
    cases j using Fin.cases
    · exact hey
    · rename_i k
      have hk:k=0:=Fin.eq_zero k
      subst k;rfl
  apply Subtype.ext
  rw [hE,cutCode_seq]
  rfl

/-- Actual cut interpretation has precisely the source halving function
msp(y,1) and zero in the already established open PIND theorem. -/
theorem actual_PIND_source {n:Nat}(p:OpenFormula (n+1))(x:BArgs n)
    (h0:cutEval (pushB (cutCode .zero Fin.elim0) x) p)
    (hs:∀ y:BNum,cutEval (pushB (cutCode .msp ![y,oneB]) x) p→cutEval (pushB y x) p):
    ∀ y:BNum,cutEval (pushB y x) p:=by
  apply cut_open_PIND p x
  · simpa only [zeroB_source] using h0
  · intro y hy
    exact hs y (by rwa [halfB_source] at hy)

#print axioms cutTerm_var
#print axioms cutTerm_app
#print axioms zeroB_source
#print axioms halfB_source
#print axioms actual_PIND_source
end
end ATG.BinaryPVCompositional
