import BoundarySelect3614
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms
open ATG.BinaryPVGrammarIndependence
noncomputable section
set_option maxHeartbeats 4000000

def headMap3614 {n:Nat}(t:Term (n+1)):Sub (n+1) (n+1):=
  Fin.cases t (fun j=>.var j.succ)

def boundaryLaw3614 {n:Nat}(p:OpenFormula (n+1)):OpenFormula (n+1):=
  .imp (.and (openSub (headMap3614 z) p) (.not p))
    (.and (.not (openSub (headMap3614 (boundary3614 p)) p))
      (openSub (headMap3614 (ms (boundary3614 p) one)) p))

theorem headMap_exact3614 (P:Structure){n:Nat}(x:Env P n)(y:P.Carrier)(t:Term (n+1)):
    envSub P (extend y x) (headMap3614 t)=extend (value P t (extend y x)) x:=by
  funext j;cases j using Fin.cases <;> rfl

theorem half_value3614 (P:Structure){n:Nat}(x:Env P n)(t:Term n):
    value P (ms t one) x=P.func .msp ![value P t x,P.func .succ (fun _=>P.func .zero Fin.elim0)]:=by
  change P.func .msp (fun j=>value P (![t,one] j) x)=_
  congr 1
  funext j;fin_cases j
  · rfl
  · exact one_value P x

theorem boundaryLaw_exact3614 (P:Structure){n:Nat}(p:OpenFormula (n+1))(x:Env P n)(y:P.Carrier):
    Holds P (extend y x) (embedOpen (boundaryLaw3614 p))↔
      (Holds P (extend (P.func .zero Fin.elim0) x) (embedOpen p)∧
       ¬Holds P (extend y x) (embedOpen p)→
        let b:=value P (boundary3614 p) (extend y x)
        ¬Holds P (extend b x) (embedOpen p)∧
          Holds P (extend (P.func .msp ![b,P.func .succ (fun _=>P.func .zero Fin.elim0)]) x) (embedOpen p)):=by
  unfold boundaryLaw3614
  simp only [embedOpen,Holds,openSub_exact,headMap_exact3614,zero_value,half_value3614]

theorem boundaryLaw_standard3614 {n:Nat}(p:OpenFormula (n+1))(u:Args (n+1)):
    standardEval u (boundaryLaw3614 p):=by
  let x:Args n:=fun j=>u j.succ
  let y:Nat:=u 0
  have hu:extend y x=u:=by funext j;cases j using Fin.cases <;> rfl
  rw [←standard_open,←hu,boundaryLaw_exact3614]
  intro h
  have h0:standardEval (extend 0 x) p:=(standard_open _ _).mp h.1
  have hy:¬standardEval (extend y x) p:=fun hh=>h.2 ((standard_open _ _).mpr hh)
  obtain ⟨hn,hp⟩:=boundary_standard3614 p x y h0 hy
  rw [standard_value]
  exact ⟨fun hh=>hn ((standard_open _ _).mp hh),(standard_open _ _).mpr hp⟩

-- All UOpen models satisfy the ACTUAL historical syntactic PIND axiom,
-- not just a bounded induction schema in a different language.
theorem pind_UOpen3614 {P:Structure}(HU:UOpen P){n:Nat}(p:OpenFormula (n+1))(x:Env P n):
    Holds P x (pind p):=by
  change Holds P x (pindBase p)→
    (∀ y:P.Carrier,Holds P (extend y x) (pindParent p)→Holds P (extend y x) (embedOpen p))→
    ∀ y:P.Carrier,Holds P (extend y x) (embedOpen p)
  intro h0 hs y
  classical
  by_contra hy
  have hz: Holds P (extend (P.func .zero Fin.elim0) x) (embedOpen p):=by
    have hh:=(holds_instance P (embedOpen p) z x).mp h0
    rw [zero_value] at hh
    exact hh
  have hw:=(boundaryLaw_exact3614 P p x y).mp
    (HU _ (boundaryLaw_standard3614 p) (extend y x))
  obtain ⟨hn,hp⟩:=hw ⟨hz,hy⟩
  let b:=value P (boundary3614 p) (extend y x)
  have hparent:Holds P (extend b x) (pindParent p):=by
    apply (holds_subst P _ _ _).mpr
    rw [parent_env]
    exact hp
  exact hn (hs b hparent)

theorem axioms_UOpen3614 {P:Structure}(HU:UOpen P){n:Nat}(p:Form n)(hp:Ax p):
    ∀x:Env P n,Holds P x p:=by
  cases hp with
  | base p hp=>exact HU _ (basic_standard p hp)
  | term t=>exact HU _ (termAxiom_standard t)
  | «notation» g h0 h1 b p hp=>exact HU _ (notationAxioms_standard g h0 h1 b p hp)
  | «induction» p=>exact pind_UOpen3614 HU p

theorem proof_sound_UOpen3614 {P:Structure}(HU:UOpen P){n:Nat}{Γ:List (Form n)}{p:Form n}
    (h:Derives Γ p)(x:Env P n)(hx:validContext P x Γ):Holds P x p:=
  sound P (axioms_UOpen3614 HU) h x hx

theorem closed_sound_UOpen3614 {P:Structure}(HU:UOpen P){p:Form 0}
    (h:Derives [] p):Holds P Fin.elim0 p:=
  proof_sound_UOpen3614 HU h Fin.elim0 (by simp [validContext])

#print axioms headMap_exact3614
#print axioms half_value3614
#print axioms boundaryLaw_exact3614
#print axioms boundaryLaw_standard3614
#print axioms pind_UOpen3614
#print axioms axioms_UOpen3614
#print axioms proof_sound_UOpen3614
#print axioms closed_sound_UOpen3614
end
end G3510
