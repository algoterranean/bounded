import PaperIVLocalNormalization1080
import PaperIVLocalTower1081

/-! A literal symbolic tower descriptor for the SAME explicit 3-local
family. Six tagged relations encode the base, quadratic generator
predecessors, both numerator labels and both unit-pivot labels.
Existence of this compact syntactic record is an actual V0 comprehension
theorem; genuine field interpretation is a separate algebraic theorem.
No expanded basis or hidden root is part of the descriptor. -/
namespace ATG.PaperIVLocal1081
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.MonotoneTV0 ATG.NonstandardStrings ATG.CanonicalStrings ATG.StandardV0
open PaperI.NativeFormula
noncomputable section

def address (t i j : Nat) := pairN (pairN t i) j
def towerBound (n : Nat) := address 5 (n+2) (n+2)+1

/-- N=n+1. Tag 0: base generator label 0 with constant 2.
Tag 1: stage i>0 satisfying the square relation to predecessor j.
Tags 2 and 3: duplicate numerator generator indices.
Tags 4 and 5: both explicit constant-one homogeneous pivots. -/
def Slot (n t i j : Nat) : Prop :=
  (t=0 ∧ i=0 ∧ j=2) ∨
  (t=1 ∧ i=j+1 ∧ i≤n+1) ∨
  ((t=2 ∨ t=3) ∧ i≤n ∧ i+j=n+1) ∨
  ((t=4 ∨ t=5) ∧ i≤n ∧ j=1)

def Allowed (n b : Nat) : Prop :=
  ∃ t≤5,∃ i≤n+2,∃ j≤n+2, b=address t i j ∧ Slot n t i j

def SymbolicRecord (n : Nat) (W : List Bool) : Prop :=
  W.length≤towerBound n ∧ ∀ b<towerBound n,rawBit b W ↔ Allowed n b

def pairE (a b : E) : E := fun z=>pairT (a z) (b z)
def addrE (t i j : E) : E := pairE (pairE t i) j

def towerBoundTerm : NTerm :=
  (succ (addrE (numeral 5) (add (free 0) (numeral 2)) (add (free 0) (numeral 2)))) 0

def slotFormula (n t i j : E) : P :=
  or (and (eq t zero) (and (eq i zero) (eq j (numeral 2))))
  (or (and (eq t one) (and (eq i (succ j)) (le i (succ n))))
  (or (and (or (eq t (numeral 2)) (eq t (numeral 3)))
       (and (le i n) (eq (add i j) (succ n))))
      (and (or (eq t (numeral 4)) (eq t (numeral 5))) (and (le i n) (eq j one)))))

def bitFormula : Formula :=
  (existsN (numeral 5) fun t=>existsN (add (free 1) (numeral 2)) fun i=>
   existsN (add (free 1) (numeral 2)) fun j=>
     and (eq (free 0) (addrE t i j)) (slotFormula (free 1) t i j)) 0

/-- Exactly the universal closure of one literal bounded comprehension
instance. This is a checked proof in the actual syntactic calculus. -/
def SymbolicSentence : FullFormula := .allN (V0.comp towerBoundTerm bitFormula)

theorem symbolic_V0_proved : Provable V0.Axiom SymbolicSentence :=
  .allNI (.axiomOf (.compOf _ _))

theorem symbolic_TV0_proved : Provable TV0Axiom SymbolicSentence :=
  derives_mono (fun _ h=>Or.inl h) symbolic_V0_proved

theorem bound_polynomial (n : Nat) :
    towerBound n=n^4+36*n^3+449*n^2+2252*n+3911 := by
  unfold towerBound address pairN
  ring

theorem bound_address {n t i j : Nat} (ht : t≤5) (hi : i≤n+2) (hj : j≤n+2) :
    address t i j<towerBound n :=
  Nat.lt_succ_of_le (pair_monotone (pair_monotone ht hi) hj)

theorem slot_bounds {n t i j : Nat} (h : Slot n t i j) : t≤5 ∧ i≤n+2 ∧ j≤n+2 := by
  rcases h with h|h|h|h <;> omega

theorem address_injective {t i j t' i' j' : Nat}
    (h : address t i j=address t' i' j') : t=t' ∧ i=i' ∧ j=j' := by
  obtain ⟨ha,hj⟩ := pair_injective h
  obtain ⟨ht,hi⟩ := pair_injective ha
  exact ⟨ht,hi,hj⟩

theorem allowed_slot {n t i j : Nat} :
    Allowed n (address t i j) ↔ Slot n t i j := by
  constructor
  · rintro ⟨t',ht,i',hi,j',hj,he,hs⟩
    obtain ⟨h1,h2,h3⟩ := address_injective he
    simpa [h1,h2,h3] using hs
  · intro h
    obtain ⟨ht,hi,hj⟩ := slot_bounds h
    exact ⟨t,ht,i,hi,j,hj,rfl,h⟩

theorem symbolic_record_bit {n : Nat} {W : List Bool} (h : SymbolicRecord n W)
    (t i j : Nat) : rawBit (address t i j) W ↔ Slot n t i j := by
  constructor
  · intro hb
    have hl := (rawBit_lt hb).trans_le h.1
    exact allowed_slot.mp ((h.2 _ hl).mp hb)
  · intro hs
    obtain ⟨ht,hi,hj⟩ := slot_bounds hs
    exact (h.2 _ (bound_address ht hi hj)).mpr (allowed_slot.mpr hs)

theorem symbolic_record_length {n : Nat} {W : List Bool} (h : SymbolicRecord n W) :
    W.length≤n^4+36*n^3+449*n^2+2252*n+3911 := (bound_polynomial n) ▸ h.1

theorem bitFormula_standard (n b : Nat) (s : SEnv stdModel) :
    Eval stdModel (fun j=>if j=0 then b else n) s bitFormula ↔ Allowed n b := by
  unfold bitFormula slotFormula addrE pairE Allowed Slot address
  simp [PaperI.NativeFormula.existsN,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.eq,PaperI.NativeFormula.le,PaperI.NativeFormula.free,
    PaperI.NativeFormula.succ,PaperI.NativeFormula.add,PaperI.NativeFormula.zero,
    PaperI.NativeFormula.one,PaperI.NativeFormula.numeral,PaperI.NativeFormula.natTerm,
    Eval,evalTerm,stdModel,push,pairT,pairN,two_mul]

theorem tower_bound_std (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    evalTerm stdCanonical n s towerBoundTerm=towerBound (n 0) := by
  unfold towerBoundTerm towerBound addrE pairE address
  simp [PaperI.NativeFormula.succ,PaperI.NativeFormula.add,PaperI.NativeFormula.free,
    PaperI.NativeFormula.numeral,PaperI.NativeFormula.one,PaperI.NativeFormula.natTerm,
    evalTerm,stdCanonical,pairT,pairN]
  ring

theorem bit_scope : formulaScoped 2 0 bitFormula := by
  simp [bitFormula,slotFormula,addrE,pairE,PaperI.NativeFormula.existsN,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,PaperI.NativeFormula.eq,PaperI.NativeFormula.le,
    PaperI.NativeFormula.free,PaperI.NativeFormula.succ,PaperI.NativeFormula.add,
    PaperI.NativeFormula.zero,PaperI.NativeFormula.one,PaperI.NativeFormula.numeral,
    PaperI.NativeFormula.natTerm,formulaScoped,termScoped,pairT]

theorem bit_canonical (n : NEnv stdCanonical) (s : SEnv stdCanonical) (b : Nat) :
    Eval stdCanonical (push b n) s bitFormula ↔ Allowed (n 0) b := by
  rw [std_absoluteness]
  apply (formula_local (M:=stdModel) bitFormula bit_scope
    (n':=fun j=>if j=0 then b else n 0) (s':=stdInclusion.sImage s) ?_ ?_).trans
    (bitFormula_standard (n 0) b _)
  · intro j hj
    cases j with
    | zero=>rfl
    | succ j=>cases j with | zero=>rfl | succ j=>omega
  · intro j hj
    rfl

theorem symbolic_body_standard (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s (V0.comp towerBoundTerm bitFormula) ↔
      ∃ W : stdCanonical.Str,SymbolicRecord (n 0) W.val := by
  rw [V0.comp_semantics,tower_bound_std]
  constructor
  · rintro ⟨W,hL,hB⟩
    refine ⟨W,hL,?_⟩
    intro b hb
    exact (hB b (Nat.lt_iff_le_and_ne.mp hb)).trans (bit_canonical n s b)
  · rintro ⟨W,hL,hB⟩
    refine ⟨W,hL,?_⟩
    intro b hb
    exact (hB b (Nat.lt_iff_le_and_ne.mpr hb)).trans (bit_canonical n s b).symm

/-- The compact descriptor is provable whereas the full flat field point
sentence is not: there is no reverse deduction in either old calculus. -/
theorem symbolic_not_flat_V0 :
    ¬ Provable V0.Axiom (.implies SymbolicSentence ATG.PaperIVLocal1079.FieldSentence) := by
  intro h
  exact ATG.PaperIVLocal1079.FieldSentence_V0_independent.1 (.impE h symbolic_V0_proved)

theorem symbolic_not_flat_TV0 :
    ¬ Provable TV0Axiom (.implies SymbolicSentence ATG.PaperIVLocal1079.FieldSentence) := by
  intro h
  exact ATG.PaperIVLocal1079.FieldSentence_TV0_independent.1 (.impE h symbolic_TV0_proved)

#print axioms symbolic_V0_proved
#print axioms symbolic_TV0_proved
#print axioms bound_polynomial
#print axioms bound_address
#print axioms slot_bounds
#print axioms address_injective
#print axioms allowed_slot
#print axioms symbolic_record_bit
#print axioms symbolic_record_length
#print axioms bitFormula_standard
#print axioms tower_bound_std
#print axioms bit_scope
#print axioms bit_canonical
#print axioms symbolic_body_standard
#print axioms symbolic_not_flat_V0
#print axioms symbolic_not_flat_TV0
end
end ATG.PaperIVLocal1081
