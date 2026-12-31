import CanonicalModel3574
namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof
open ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 4000000

def deferredEnv3574 {α:Type}(E D F Z a w:α):Fin 6→α:=
  extend w (extend a (extend Z (extend F (extend D (extend E Fin.elim0)))))
def deferredCanonMap3574:Sub 5 6:=![.var 1,.var 2,.var 3,.var 4,.var 5]
def deferredCheckMap3574:Sub 6 6:=![.var 1,.var 2,.var 0,.var 3,.var 4,.var 5]
def canonicalDeferredAtom3574:OpenFormula 6:=
  .and (openSub deferredCanonMap3574 canonAtom3574)
    (openSub deferredCheckMap3574 actualReducedAtom)
def CanonicalDeferredD3574:Form 0:=
  .some (.some (.all (.some (.some (.all (embedOpen canonicalDeferredAtom3574))))))

theorem deferred_atom_exact3574 (P:Structure)(E D F Z a w:P.Carrier):
    Holds P (deferredEnv3574 E D F Z a w) (embedOpen canonicalDeferredAtom3574)↔
    CanonM3574 P E D F Z a∧Holds P (sixEnv E D F w Z a) (embedOpen actualReducedAtom):=by
  let x:=deferredEnv3574 E D F Z a w
  have ha:envSub P x deferredCanonMap3574=fiveEnv3574 E D F Z a:=by
    funext j;fin_cases j <;> rfl
  have hb:envSub P x deferredCheckMap3574=sixEnv E D F w Z a:=by
    funext j;fin_cases j <;> rfl
  change (Holds P x (embedOpen (openSub deferredCanonMap3574 canonAtom3574))∧
    Holds P x (embedOpen (openSub deferredCheckMap3574 actualReducedAtom)))↔_
  rw [openSub_exact,ha,openSub_exact,hb,canon_atom_exact3574]
  rfl

theorem model_anchor_base3574 {P:Structure}(HU:UOpen P)(E D F Z a w Z' a':P.Carrier)
    (h:BaseM3574 P E D F Z a)
    (h':Holds P (sixEnv E D F w Z' a') (embedOpen actualReducedAtom)):
    Holds P (sixEnv E D F w Z a) (embedOpen actualReducedAtom):=by
  let x:Env P 8:=![a',Z',w,a,Z,F,D,E]
  have h0:Holds P (sixEnv (x 7) (x 6) (x 5) (value P z x) (x 4) (x 3)) (embedOpen actualReducedAtom):=by
    rw [value_zeroWord3574]
    exact h
  exact anchor_model3566 HU x h0 h'

theorem canonicalDeferred_equiv3574 {P:Structure}(HU:UOpen P):
    Holds P Fin.elim0 CanonicalDeferredD3574↔Holds P Fin.elim0 BinaryTDec:=by
  rw [←actual_reduced_model_equiv HU,anchor_quantifier_equiv3566 HU]
  change (∃E D:P.Carrier,∀F:P.Carrier,∃Z a:P.Carrier,∀w:P.Carrier,
    Holds P (deferredEnv3574 E D F Z a w) (embedOpen canonicalDeferredAtom3574))↔_
  simp only [deferred_atom_exact3574]
  constructor
  · rintro ⟨E,D,h⟩
    exact ⟨E,D,fun F=>by obtain ⟨Z,a,hr⟩:=h F;exact ⟨Z,a,fun w=>(hr w).2⟩⟩
  · rintro ⟨E,D,h⟩
    refine ⟨E,D,?_⟩
    intro F
    obtain ⟨Z,a,hr⟩:=h F
    have h0:BaseM3574 P E D F Z a:=hr (zeroWord3574 P)
    obtain ⟨C,b,hc⟩:=canon_choice_model3574 HU E D F Z a h0
    refine ⟨C,b,fun w=>⟨hc,?_⟩⟩
    exact model_anchor_base3574 HU E D F C b w Z a hc.1 (hr w)

#print axioms deferred_atom_exact3574
#print axioms model_anchor_base3574
#print axioms canonicalDeferred_equiv3574
end
end G3510
