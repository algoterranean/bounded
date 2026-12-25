import GuardedDualOmission
import CoordinateSelector

/-! Actual countable diagonal common seed for the two-generator
mixed-prime model. The finite portfolio premise demands both
failures on ONE concatenated input at EACH sufficiently large host;
it is not separate per-coordinate avoidance. -/
namespace ATG.GuardedDualPrograms
open ATG.TwoSorted ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.CoordinateResourcePrograms ATGPaperIIIModSyntax ATGPaperIIIModTheory ATGPaperIIITrace
open ATG.GuardedResourcePrograms (rate closedTwoPrime universalClose guardedNativeGrant)
noncomputable section

def programAt (j : Nat) : DProgram := (Encodable.decode (α:=DProgram) j).getD .empty

theorem programAt_complete (t : DProgram) : programAt (Encodable.encode t)=t := by
  simp [programAt,Encodable.encodek]

def pairAvoids (P : DualParams) (n : Nat) (X : List Bool) (w : DProgram) : Prop :=
  ¬ModLocal P.p (min (P.leftN n) (n+2)) (sliceInput 0 (P.leftN n) X)
      (getS (runD P n X w)) ∧
  ¬ModLocal P.q (min (P.rightN n) (n+2)) (sliceInput (P.leftN n) (P.rightN n) X)
      (getS (runD P n X w))

/-- Exact remaining finite-portfolio condition, requiring joint failure
    on the SAME physical carrier, against all finitely listed programs. -/
def FiniteJointAvoidance (P : DualParams) (host : Nat→Nat) : Prop :=
  ∀ k,∀ᶠ i in (U : Filter Nat), ∃ X : List Bool,
    X.length≤host i+2 ∧ ∀ j<k,pairAvoids P (host i) X (programAt j)

theorem dual_common_seed (P : DualParams) (host : Nat→Nat)
    (hf : FiniteJointAvoidance P host) :
    ∃ G : DualSeed,G.P=P ∧ G.host=host ∧
      ∀ w : DProgram,∀ᶠ i in (U : Filter Nat),
        ¬ModLocal P.p (nr G .leftSize i) (sr G .leftInput i) (sr G w i) ∧
        ¬ModLocal P.q (nr G .rightSize i) (sr G .rightInput i) (sr G w i) := by
  let R (j i : Nat) (X : List Bool) :=
    X.length≤host i+2 ∧ pairAvoids P (host i) X (programAt j)
  have hh : ∀ k,∀ᶠ i in (U : Filter Nat), ∃ X,∀ j<k,R j i X := by
    intro k
    exact (hf k).mono fun i hi=>by
      obtain ⟨X,hX,hA⟩ := hi
      exact ⟨X,fun j hj=>⟨hX,hA j hj⟩⟩
  obtain ⟨X,hX⟩ := ATG.CoordinateSelector.common_avoidance R hh
  let Y (i : Nat) := if (X i).length≤host i+2 then X i else []
  have hY : ∀ i,(Y i).length≤host i+2 := by
    intro i
    unfold Y
    split <;> simp_all
  let G : DualSeed := ⟨P,host,Y,hY⟩
  refine ⟨G,rfl,rfl,?_⟩
  intro w
  apply (hX (Encodable.encode w)).mono
  intro i hi
  have he : Y i=X i := if_pos hi.1
  have hp := hi.2
  rw [programAt_complete] at hp
  change pairAvoids P (host i) (Y i) w
  rwa [he]

/-- Numeric cap adequate for all polynomially bounded represented
numbers gives the literal source cap condition, independent of the
chosen jointly hard input carrier. -/
def NumericalCap (host K : Nat→Nat) (a d : Nat) : Prop :=
  ∀ D,∀ᶠ i in (U : Filter Nat),∀ r x,
    x≤(host i+2)^D → Guard a d r x → r≤K (host i)

theorem numerical_cap_to_actual (G : DualSeed) (K : Nat→Nat) (a d : Nat)
    (hc : NumericalCap G.host K a d) :
    CapAdequate G K a d := by
  intro r x
  obtain ⟨D,hD⟩ := all_host_bound G x
  apply (hc D).mono
  intro i hi hg
  exact hi _ _ (bound_getN (hD i)) hg

/-- The closed disjunction nonproof now follows from one precise finite
paired-portfolio condition and numerical cap/guard conditions. The
actual source model, countable diagonal and all actual proof-side
implications are checked. Establishing the finite paired-portfolio
condition by resource approximation is the remaining hardness step. -/
theorem finite_joint_to_nonproof (P : DualParams) (host : Nat→Nat)
    (hf : FiniteJointAvoidance P host)
    (s t b : ℝ) (hp : 0<P.p) (hq : 0<P.q)
    (hP : ∀ a d : Nat,0<a → 0<d → a<d → rate a d<s → NumericalCap host P.capP a d)
    (hQ : ∀ a d : Nat,0<a → 0<d → a<d → rate a d<t → NumericalCap host P.capQ a d)
    (hB : ∀ a d : Nat,0<a → 0<d → a<d → rate a d<b → NumericalCap host P.capNative a d)
    (a d c e : Nat)
    (hgp : ∀ᶠ i in (U : Filter Nat),Guard a d (min (P.leftN (host i)) (host i+2)) (host i+2))
    (hgq : ∀ᶠ i in (U : Filter Nat),Guard c e (min (P.rightN (host i)) (host i+2)) (host i+2)) :
    ¬ATG.TwoSorted.FullFormula.Provable (closedTwoPrime P.p P.q s t b)
      (.or (universalClose (guardedNativeGrant a d P.p))
        (universalClose (guardedNativeGrant c e P.q))) := by
  obtain ⟨G,hP',hh',ha⟩ := dual_common_seed P host hf
  subst P
  subst host
  have hP'' := fun a d ha hd had hr=>numerical_cap_to_actual G G.P.capP a d (hP a d ha hd had hr)
  have hQ'' := fun a d ha hd had hr=>numerical_cap_to_actual G G.P.capQ a d (hQ a d ha hd had hr)
  have hB'' := fun a d ha hd had hr=>numerical_cap_to_actual G G.P.capNative a d (hB a d ha hd had hr)
  have hgp' : ∀ᶠ i in (U : Filter Nat),0<nr G .base i ∧ Guard a d (nr G .leftSize i) (nr G .base i) :=
    hgp.mono fun i hi=>⟨by change 0<G.host i+2; omega,hi⟩
  have hgq' : ∀ᶠ i in (U : Filter Nat),0<nr G .base i ∧ Guard c e (nr G .rightSize i) (nr G .base i) :=
    hgq.mono fun i hi=>⟨by change 0<G.host i+2; omega,hi⟩
  exact actual_joint_closed_nonproof G s t b hp hq hP'' hQ'' hB'' a d c e hgp' hgq'
    (fun w=>(ha w).mono fun i hi=>hi.1) (fun w=>(ha w).mono fun i hi=>hi.2)

#print axioms programAt_complete
#print axioms dual_common_seed
#print axioms numerical_cap_to_actual
#print axioms finite_joint_to_nonproof
end
end ATG.GuardedDualPrograms
