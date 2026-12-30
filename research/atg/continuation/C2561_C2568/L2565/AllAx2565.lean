import NotationAx2565
import BinaryFormula2565
namespace ATG.PAResearch.L2565
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.PAResearch.L2557
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction ATG.BinaryPVDefiningAxioms ATG.BinaryPVProof
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.PaperII.BinarySharpSAT1071
open Arithmetic (feval)
variable (A:Arithmetic.{0}) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "Q" => expanded_half A C0
local notation "B0" => actualBinary A P

theorem actual_pind {n:Nat} (p:OpenFormula (n+1)) (x:Fin n→A.α) :
    Holds B0 x (pind p) := by
  intro h0 hs k
  have hb:Holds B0 (extend A.zero x) (embedOpen p) := by
    have h:=(holds_instance B0 (embedOpen p) z x).mp h0
    rw [val_z A P] at h
    exact h
  apply binary_strong_induction A P (embedOpen p) x _ k
  intro y ih
  by_cases hy:y=A.zero
  · subst y;exact hb
  · apply hs y
    apply (holds_subst B0 _ _ _).mpr
    have he:envSub B0 (extend y x) (Fin.cases (ms (.var 0) one) (fun j=>.var j.succ))=
      extend ((Q).half y) x := by
      funext j
      cases j using Fin.cases with
      | zero=>
        change value B0 (ms (.var 0) one) (extend y x)=_
        rw [val_ms A P,val_one A P,msp_one A P]
        rfl
      | succ j=>rfl
    rw [he]
    exact ih _ (half_lt A P _ hy)

theorem actual_ordinary {n:Nat}(p:BForm (n+1))(x:Fin n→A.α) :
    Holds B0 x (ordinaryIND p) := by
  intro h0 hs
  apply binary_induction A P (bEmbed p) x
  · have h:=(holds_instance B0 _ z x).mp h0
    rw [val_z A P] at h
    exact h
  · intro y hy
    have h:=(holds_subst B0 _ _ _).mp (hs y hy)
    rw [successor_env] at h
    exact h

theorem actual_binary_axioms {n:Nat}(p:Form n)(hp:Ax p)(x:Fin n→A.α):Holds B0 x p := by
  cases hp with
  | base p h=>exact basic_actual A P p h x
  | term t=>exact term_actual A P t x
  | «notation» g h0 h1 b p h=>exact notation_actual A P g h0 h1 b p h x
  | «induction» p=>exact actual_pind A P p x

theorem actual_binary_sharp_extra (p:Form 0) (hp:SharpExtra p) :
    Holds B0 Fin.elim0 p := by
  obtain ⟨n,q,_,rfl⟩:=hp
  exact closeAll_true B0 _ (actual_ordinary A P q)

-- Any actual PV-sharp derivation is sound in the canonical binary
-- expansion of every genuine pure PA model.
theorem sharp_sound_PA (p:Form 0) (h:SharpProvable p) :
    Holds B0 Fin.elim0 p := by
  obtain ⟨Γ,hΓ,hd⟩:=h
  exact sound B0 (actual_binary_axioms A P) hd Fin.elim0
    (fun q hq=>actual_binary_sharp_extra A P q (hΓ q hq))

include P in
theorem actual_PA_proof_transfer_pos (h:SharpProvable BinaryTDec) (ρ:A.Env) :
    feval A ρ PA_TDec :=
  (actual_binary_named_PA A P ρ).mpr (sharp_sound_PA A P _ h)

include P in
theorem actual_PA_proof_transfer_neg (h:SharpProvable (.not BinaryTDec)) (ρ:A.Env) :
    ¬feval A ρ PA_TDec :=
  fun hv=>sharp_sound_PA A P _ h ((actual_binary_named_PA A P ρ).mp hv)

theorem PA_model_pair_sharp_independence
    (hpos:∃ A:Arithmetic.{0},∃ P:ModelsPA A,∃ρ:A.Env,feval A ρ PA_TDec)
    (hneg:∃ A:Arithmetic.{0},∃ P:ModelsPA A,∃ρ:A.Env,¬feval A ρ PA_TDec) :
    ¬SharpProvable BinaryTDec ∧ ¬SharpProvable (.not BinaryTDec) := by
  obtain ⟨Apos,Ppos,ρpos,hp⟩:=hpos
  obtain ⟨Aneg,Pneg,ρneg,hn⟩:=hneg
  exact ⟨fun h=>hn (actual_PA_proof_transfer_pos Aneg Pneg h ρneg),
    fun h=>actual_PA_proof_transfer_neg Apos Ppos h ρpos hp⟩

#print axioms actual_pind
#print axioms actual_ordinary
#print axioms actual_binary_axioms
#print axioms actual_binary_sharp_extra
#print axioms sharp_sound_PA
#print axioms actual_PA_proof_transfer_pos
#print axioms actual_PA_proof_transfer_neg
#print axioms PA_model_pair_sharp_independence
end ATG.PAResearch.L2565
