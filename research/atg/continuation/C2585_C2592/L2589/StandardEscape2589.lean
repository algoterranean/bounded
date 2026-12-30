import WindowGrowth2589
namespace ATG.PAResearch.L2589
set_option maxHeartbeats 800000
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2581
open Arithmetic (feval push)

def StandardNat : Arithmetic.{0} where
  α:=Nat
  zero:=0
  succ:=Nat.succ
  add:=Nat.add
  mul:=Nat.mul
  le:=Nat.le
  lt:=Nat.lt
  rem:=Nat.mod

theorem StandardNat_PA : ModelsPA StandardNat := by
  constructor
  · intro p hp ρ
    simp [PeanoAxioms] at hp
    rcases hp with h|h|h|h|h|h
    · subst p; exact fun x=>Nat.succ_ne_zero x
    · subst p; exact fun x y h=>Nat.succ.inj h
    · subst p; exact fun x=>Nat.add_zero x
    · subst p; exact fun x y=>Nat.add_succ x y
    · subst p; exact fun x=>Nat.mul_zero x
    · subst p; exact fun x y=>Nat.mul_succ x y
  · intro f ρ hb hs n
    induction n with
    | zero=>exact hb
    | succ n ih=>exact hs n ih

theorem standard_term_eval (t:PATerm) (ρ:Nat→Nat):
    Arithmetic.teval StandardNat ρ t=t.evalE ρ := by
  induction t <;> simp_all [Arithmetic.teval,StandardNat,PATerm.evalE]

theorem standard_formula_eval (f:DFormula) (ρ:Nat→Nat):
    feval StandardNat ρ f ↔ f.evalE ρ := by
  have hp (x:Nat) (η:Nat→Nat):Arithmetic.push (A:=StandardNat) x η=pushE x η := by
    funext i;cases i <;> rfl
  induction f generalizing ρ with
  | eq s t=>
    change (Arithmetic.teval StandardNat ρ s=Arithmetic.teval StandardNat ρ t)↔_
    rw [standard_term_eval,standard_term_eval]
    rfl
  | neg f ih=>
    change (¬feval StandardNat ρ f)↔_
    exact not_congr (ih ρ)
  | imp f g ih jh=>
    change (feval StandardNat ρ f→feval StandardNat ρ g)↔_
    exact imp_congr (ih ρ) (jh ρ)
  | all f ih=>
    change (∀x:Nat,feval StandardNat (push x ρ) f)↔_
    exact forall_congr' (fun x=>by simpa only [hp] using ih (push (A:=StandardNat) x ρ))
  | ex f ih=>
    change (∃x:Nat,feval StandardNat (push x ρ) f)↔_
    exact exists_congr (fun x=>by simpa only [hp] using ih (push (A:=StandardNat) x ρ))

theorem standard_named_PeqNP (ρ:Nat→Nat):
    feval StandardNat ρ PA_TDec ↔ PNP.Complexity.PeqNP :=
  (standard_formula_eval _ _).trans (actual_PA_TDec_standard_iff ρ)

-- Escape criterion stated on ordinary numerical input/code bounds.
theorem standard_positive_of_escape
    (escape:∀f:DFormula,ModelTotal f→∃K B,feval StandardNat (windowEnv StandardNat B K) f∧
      ¬Covers StandardNat StandardNat_PA K B):
    PositivePA :=
  positive_of_window_escape StandardNat StandardNat_PA escape

-- Explicit standard negative model plus positive model under escape.  No
-- assertion of actual proof-system incompleteness absent the escape hypothesis.
theorem standard_pair_of_escape (hneg:¬feval StandardNat (fun _=>(0:Nat)) PA_TDec)
    (escape:∀f:DFormula,ModelTotal f→∃K B,feval StandardNat (windowEnv StandardNat B K) f∧
      ¬Covers StandardNat StandardNat_PA K B):
    (∃M:Arithmetic.{0},ModelsPA M∧∃ρ:M.Env,feval M ρ PA_TDec)∧
    (∃N:Arithmetic.{0},ModelsPA N∧∃ρ:N.Env,¬feval N ρ PA_TDec) :=
  ⟨standard_positive_of_escape escape,⟨StandardNat,StandardNat_PA,(fun _=>(0:Nat)),hneg⟩⟩

theorem standard_pair_of_PneNP_escape (hneg:¬PNP.Complexity.PeqNP)
    (escape:∀f:DFormula,ModelTotal f→∃K B,feval StandardNat (windowEnv StandardNat B K) f∧
      ¬Covers StandardNat StandardNat_PA K B):
    (∃M:Arithmetic.{0},ModelsPA M∧∃ρ:M.Env,feval M ρ PA_TDec)∧
    (∃N:Arithmetic.{0},ModelsPA N∧∃ρ:N.Env,¬feval N ρ PA_TDec) :=
  standard_pair_of_escape (fun h=>hneg ((standard_named_PeqNP (fun _=>(0:Nat))).mp h)) escape


theorem std_lt (x y:Nat):ltP StandardNat x y↔x<y := by
  change (∃d:Nat,x+Nat.succ d=y)↔_
  constructor
  · rintro ⟨d,rfl⟩;omega
  · intro h;exact ⟨y-x-1,by omega⟩

theorem std_positive (d:Nat):leP StandardNat (oneA StandardNat) d↔1≤d := by
  change (∃k:Nat,1+k=d)↔_
  constructor
  · rintro ⟨k,rfl⟩;omega
  · intro h;exact ⟨d-1,by omega⟩

-- A failed rectangle cover is exactly a genuine surviving historical
-- machine/degree candidate on all inputs below the proposed bound.
theorem standard_not_covers_iff (K B:Nat):
    ¬Covers StandardNat StandardNat_PA K B ↔
      ∃e d:Nat,e<K∧d<K∧1≤d∧∀z:Nat,z<B→¬NumericBad StandardNat StandardNat_PA e d z := by
  classical
  unfold Covers
  simp only [std_lt,std_positive]
  constructor
  · intro h
    by_contra hn
    apply h
    intro e d he hd hp
    by_contra hz
    exact hn ⟨e,d,he,hd,hp,fun z hzb hbad=>hz ⟨z,hzb,hbad⟩⟩
  · rintro ⟨e,d,he,hd,hp,h⟩ hall
    obtain ⟨z,hzb,hbad⟩:=hall e d he hd hp
    exact h z hzb hbad

-- Concrete finite window sufficient condition, not an assumption of a model.
def SurvivorEscape : Prop :=
  ∀f:DFormula,ModelTotal f→∃K B e d:Nat,
    feval StandardNat (windowEnv StandardNat B K) f∧e<K∧d<K∧1≤d∧
      ∀z:Nat,z<B→¬NumericBad StandardNat StandardNat_PA e d z

theorem positive_of_survivor_escape (h:SurvivorEscape):PositivePA := by
  apply standard_positive_of_escape
  intro f hf
  obtain ⟨K,B,e,d,hgraph,he,hd,hpos,hs⟩:=h f hf
  exact ⟨K,B,hgraph,(standard_not_covers_iff K B).mpr ⟨e,d,he,hd,hpos,hs⟩⟩

#print axioms StandardNat_PA
#print axioms standard_not_covers_iff
#print axioms positive_of_survivor_escape
#print axioms standard_named_PeqNP
#print axioms standard_pair_of_PneNP_escape
#print axioms standard_positive_of_escape
#print axioms standard_pair_of_escape
end ATG.PAResearch.L2589
