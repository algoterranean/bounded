import BinaryPVInheritedInduction

/-! Actual archived intrinsic binary first-order language. These declarations
define the *object language* theories used by the recent manuscript: true
universal-open and true universal-bounded closures, Sigma1 bounded PIND,
and all bounded IND. This is not a new soundness axiom or a proposition
encoding of induction. The remaining positive-model construction is separate.
-/
namespace ATG.SevenNativeTheory2423
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVProof ATG.BinaryPVBaseAxioms
open ATG.BinaryPVGrammarIndependence
open ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.BinaryPVCut
noncomputable section
set_option maxHeartbeats 2000000

/-! The sharply bounded fragment uses length of a formed term as bound,
literally the definition in BinarySharpSAT1071. We do not import that
much larger file just to name the grammar. -/
inductive SharpB : {n : Nat} → BForm n → Prop where
  | openF {n : Nat} (p : OpenFormula n) : SharpB (.openF p)
  | not {n : Nat} {p : BForm n} : SharpB p → SharpB (.not p)
  | and {n : Nat} {p q : BForm n} : SharpB p → SharpB q → SharpB (.and p q)
  | or {n : Nat} {p q : BForm n} : SharpB p → SharpB q → SharpB (.or p q)
  | imp {n : Nat} {p q : BForm n} : SharpB p → SharpB q → SharpB (.imp p q)
  | someLen {n : Nat} (t : Term n) {p : BForm (n+1)} :
      SharpB p → SharpB (.someLE (len t) p)
  | allLen {n : Nat} (t : Term n) {p : BForm (n+1)} :
      SharpB p → SharpB (.allLE (len t) p)

/-- Standard Sigma1 bounded formulas in positive formation (NNF outside
sharply bounded subformulas). Bounded existentials may have arbitrary
term bounds; *universal* quantifiers outside sharp subformulas must
be sharply bounded. No unrestricted universal or negation constructor.
-/
inductive SigmaOne : {n : Nat} → BForm n → Prop where
  | sharp {n : Nat} {p : BForm n} : SharpB p → SigmaOne p
  | and {n : Nat} {p q : BForm n} : SigmaOne p → SigmaOne q → SigmaOne (.and p q)
  | or {n : Nat} {p q : BForm n} : SigmaOne p → SigmaOne q → SigmaOne (.or p q)
  | someLE {n : Nat} (t : Term n) {p : BForm (n+1)} :
      SigmaOne p → SigmaOne (.someLE t p)
  | allLen {n : Nat} (t : Term n) {p : BForm (n+1)} :
      SigmaOne p → SigmaOne (.allLE (len t) p)

def bpindBase {n : Nat} (p : BForm (n+1)) : Form n := instanceOf (bEmbed p) z

def bpindParent {n : Nat} (p : BForm (n+1)) : Form (n+1) :=
  subst (Fin.cases (ms (.var 0) one) (fun j => .var j.succ)) (bEmbed p)

def bpind {n : Nat} (p : BForm (n+1)) : Form n :=
  .imp (bpindBase p) (.imp (.all (.imp (bpindParent p) (bEmbed p))) (.all (bEmbed p)))

def zeroM (M : Structure) : M.Carrier := M.func .zero Fin.elim0

def oneM (M : Structure) : M.Carrier := M.func .succ (fun _ => zeroM M)

def halfM (M : Structure) (y : M.Carrier) : M.Carrier := M.func .msp ![y,oneM M]

/-- This equivalence is the literal substitution semantics of the PIND
sentence, for every model and every bounded formula, not merely open PIND. -/
theorem bpind_sem (M : Structure) {n : Nat} (p : BForm (n+1)) (x : Env M n) :
    Holds M x (bpind p) ↔
      (Holds M (extend (zeroM M) x) (bEmbed p) →
       (∀ y : M.Carrier, Holds M (extend (halfM M y) x) (bEmbed p) →
          Holds M (extend y x) (bEmbed p)) →
        ∀ y : M.Carrier, Holds M (extend y x) (bEmbed p)) := by
  have hb : Holds M x (bpindBase p) ↔ Holds M (extend (zeroM M) x) (bEmbed p) := by
    unfold bpindBase zeroM
    rw [holds_instance, zero_value]
  have hp : ∀ y : M.Carrier, Holds M (extend y x) (bpindParent p) ↔
      Holds M (extend (halfM M y) x) (bEmbed p) := by
    intro y
    unfold bpindParent halfM oneM zeroM
    rw [holds_subst, parent_env]
  simp only [bpind,Holds,hb,hp]

theorem bpind_open {n : Nat} (p : OpenFormula (n+1)) :
    bpind (.openF p) = pind p := rfl

theorem bpind_standard {n : Nat} (p : BForm (n+1)) (x : Env standardStructure n) :
    Holds standardStructure x (bpind p) := by
  apply (bpind_sem standardStructure p x).mpr
  intro hb hs y
  by_contra hn
  have hb0 : Holds standardStructure (extend (0 : Nat) x) (bEmbed p) := hb
  obtain ⟨w,_,hw,hpar⟩ :=
    failed_halving (fun a : Nat => Holds standardStructure (extend a x) (bEmbed p)) hb0 y hn
  apply hw
  apply hs w
  exact hpar

/-- Exact semantic axiom classes in the archived language. They are not
assumed effectively decidable or recursively axiomatizable. -/
def TrueOpen (f : Form 0) : Prop :=
  ∃ (n : Nat) (p : OpenFormula n),
    (∀ x : Env standardStructure n, Holds standardStructure x (embedOpen p)) ∧
    f = closeAll (embedOpen p)

def TrueBounded (f : Form 0) : Prop :=
  ∃ (n : Nat) (p : BForm n),
    (∀ x : Env standardStructure n, Holds standardStructure x (bEmbed p)) ∧
    f = closeAll (bEmbed p)

def SigmaPIND (f : Form 0) : Prop :=
  ∃ (n : Nat) (p : BForm (n+1)), SigmaOne p ∧ f = closeAll (bpind p)

def SharpIND (f : Form 0) : Prop :=
  ∃ (n : Nat) (p : BForm (n+1)), SharpB p ∧ f = closeAll (ordinaryIND p)

def BoundedIND (f : Form 0) : Prop :=
  ∃ (n : Nat) (p : BForm (n+1)), f = closeAll (ordinaryIND p)

/-- All base open PV axioms remain provided by the actual Derives calculus. -/
def PVPlusExtra (f : Form 0) : Prop := TrueOpen f ∨ SharpIND f
def S2PlusExtra (f : Form 0) : Prop := PVPlusExtra f ∨ SigmaPIND f
def T2PlusExtra (f : Form 0) : Prop := TrueBounded f ∨ BoundedIND f

def ProvableWith (extra : Form 0 → Prop) (p : Form 0) : Prop :=
  ∃ Γ : List (Form 0), (∀ q ∈ Γ, extra q) ∧ Derives Γ p

def BaseModel (M : Structure) : Prop :=
  ∀ {n : Nat} (p : Form n), Ax p → ∀ x : Env M n, Holds M x p

def ExtraModel (M : Structure) (extra : Form 0 → Prop) : Prop :=
  ∀ f, extra f → Holds M Fin.elim0 f

def Models (M : Structure) (extra : Form 0 → Prop) : Prop :=
  BaseModel M ∧ ExtraModel M extra

theorem trueOpen_standard : ExtraModel standardStructure TrueOpen := by
  rintro f ⟨n,p,h,rfl⟩
  exact closeAll_true standardStructure _ h

theorem trueBounded_standard : ExtraModel standardStructure TrueBounded := by
  rintro f ⟨n,p,h,rfl⟩
  exact closeAll_true standardStructure _ h

theorem sigmaPIND_standard : ExtraModel standardStructure SigmaPIND := by
  rintro f ⟨n,p,_,rfl⟩
  exact closeAll_true standardStructure _ (bpind_standard p)

theorem sharpIND_standard : ExtraModel standardStructure SharpIND := by
  rintro f ⟨n,p,_,rfl⟩
  exact closeAll_true standardStructure _ (ordinary_standard p)

theorem boundedIND_standard : ExtraModel standardStructure BoundedIND := by
  rintro f ⟨n,p,rfl⟩
  exact closeAll_true standardStructure _ (ordinary_standard p)

theorem pvPlus_standard : Models standardStructure PVPlusExtra := by
  refine ⟨standard_axioms,?_⟩
  rintro f (h|h)
  · exact trueOpen_standard _ h
  · exact sharpIND_standard _ h

theorem s2Plus_standard : Models standardStructure S2PlusExtra := by
  refine ⟨standard_axioms,?_⟩
  rintro f (h|h)
  · exact pvPlus_standard.2 _ h
  · exact sigmaPIND_standard _ h

theorem t2Plus_standard : Models standardStructure T2PlusExtra := by
  refine ⟨standard_axioms,?_⟩
  rintro f (h|h)
  · exact trueBounded_standard _ h
  · exact boundedIND_standard _ h

theorem actual_sound {M : Structure} {extra : Form 0 → Prop}
    (hM : Models M extra) {d : Form 0} (h : ProvableWith extra d) :
    Holds M Fin.elim0 d := by
  obtain ⟨Γ,hΓ,pr⟩ := h
  exact sound M hM.1 pr Fin.elim0 (fun f hf => hM.2 f (hΓ f hf))

theorem actual_nonproof_neg {M : Structure} {extra : Form 0 → Prop}
    (hM : Models M extra) {d : Form 0} (hd : Holds M Fin.elim0 d) :
    ¬ ProvableWith extra (.not d) := by
  intro h
  exact (actual_sound hM h) hd

theorem actual_nonproof_pos {M : Structure} {extra : Form 0 → Prop}
    (hM : Models M extra) {d : Form 0} (hd : ¬ Holds M Fin.elim0 d) :
    ¬ ProvableWith extra d := fun h => hd (actual_sound hM h)

theorem actual_independence {Mpos Mneg : Structure} {extra : Form 0 → Prop}
    (hp : Models Mpos extra) (hn : Models Mneg extra) {d : Form 0}
    (pos : Holds Mpos Fin.elim0 d) (neg : ¬ Holds Mneg Fin.elim0 d) :
    ¬ ProvableWith extra d ∧ ¬ ProvableWith extra (.not d) :=
  ⟨actual_nonproof_pos hn neg,actual_nonproof_neg hp pos⟩

theorem actual_inclusion {A B : Form 0 → Prop} (inc : ∀ p, A p → B p)
    {d : Form 0} (h : ProvableWith A d) : ProvableWith B d := by
  obtain ⟨Γ,hΓ,pr⟩ := h
  exact ⟨Γ,fun q hq => inc q (hΓ q hq),pr⟩

#print axioms bpind_sem
#print axioms bpind_open
#print axioms bpind_standard
#print axioms trueOpen_standard
#print axioms trueBounded_standard
#print axioms sigmaPIND_standard
#print axioms sharpIND_standard
#print axioms boundedIND_standard
#print axioms pvPlus_standard
#print axioms s2Plus_standard
#print axioms t2Plus_standard
#print axioms actual_sound
#print axioms actual_nonproof_neg
#print axioms actual_nonproof_pos
#print axioms actual_independence
#print axioms actual_inclusion
end
end ATG.SevenNativeTheory2423
