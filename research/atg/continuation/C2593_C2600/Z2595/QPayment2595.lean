import Mathlib.Tactic.FinCases
import BinaryPVFOL
import BinaryPVBaseAxioms

/-! Literal paid Q domain in the archived formed binary PV language. -/
namespace ATG.QPayment2595
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
noncomputable section

def length (M : Structure) (x : M.Carrier) : M.Carrier :=
  M.func .len (fun _ => x)
def Q (M : Structure) (n : M.Carrier) : M.Carrier :=
  M.func .smash ![n,n]

def PaidCap (M : Structure) (b : M.Carrier) : Prop :=
  ∃ w, M.le b (length M w)
def PaidQ (M : Structure) (n : M.Carrier) : Prop :=
  PaidCap M (Q M n)

def payCapFormula : Form 1 :=
  .some (.le (.var 1) (len (.var 0)))
def payQFormula : Form 1 :=
  .some (.le (sh (.var 1) (.var 1)) (len (.var 0)))

theorem paidCap_formula_exact (M : Structure) (b : M.Carrier) :
    Holds M (fun _ => b) payCapFormula ↔ PaidCap M b := by
  rfl

theorem paidQ_formula_exact (M : Structure) (n : M.Carrier) :
    Holds M (fun _ => n) payQFormula ↔ PaidQ M n := by
  change (∃ w, M.le (M.func .smash _) (length M w)) ↔
    ∃ w, M.le (Q M n) (length M w)
  have h (w : M.Carrier) :
      (fun i : Fin 2 => value M ((![.var 1,.var 1] : Fin 2 → Term 2) i)
        (extend w (fun _ => n))) = ![n,n] := by
    funext i
    fin_cases i <;> rfl
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,by simpa only [h w,Q] using hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,by simpa only [h w,Q] using hw⟩

structure Emb (M N : Structure) where
  f : M.Carrier → N.Carrier
  funcs : ∀ {k : Nat} (c : Code k) (a : Fin k → M.Carrier),
    f (M.func c a) = N.func c (f ∘ a)
  order : ∀ x y, M.le x y ↔ N.le (f x) (f y)

def Cofinal {M N : Structure} (e : Emb M N) : Prop :=
  ∀ w : N.Carrier, ∃ h : M.Carrier, N.le w (e.f h)

def MonotoneLength (M : Structure) : Prop :=
  ∀ a b, M.le a b → M.le (length M a) (length M b)

def TransOrder (M : Structure) : Prop :=
  ∀ a b c, M.le a b → M.le b c → M.le a c

theorem emb_length {M N : Structure} (e : Emb M N) (w : M.Carrier) :
    e.f (length M w) = length N (e.f w) := by
  exact e.funcs .len (fun _ => w)

theorem emb_Q {M N : Structure} (e : Emb M N) (n : M.Carrier) :
    e.f (Q M n) = Q N (e.f n) := by
  unfold Q
  rw [e.funcs]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- A cofinal extension cannot pay any previously unpaid old cap:
merely old length domination suffices; no induction or saturation. -/
theorem cofinal_cap_exact {M N : Structure} (e : Emb M N) (co : Cofinal e)
    (ml : MonotoneLength N) (tr : TransOrder N) (b : M.Carrier) :
    PaidCap M b ↔ PaidCap N (e.f b) := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨e.f w,?_⟩
    rw [←emb_length]
    exact (e.order _ _).mp hw
  · rintro ⟨w,hw⟩
    obtain ⟨h,hh⟩:=co w
    have hm:=tr _ _ _ hw (ml _ _ hh)
    rw [←emb_length] at hm
    exact ⟨h,(e.order _ _).mpr hm⟩

theorem cofinal_Q_exact {M N : Structure} (e : Emb M N) (co : Cofinal e)
    (ml : MonotoneLength N) (tr : TransOrder N) (n : M.Carrier) :
    PaidQ M n ↔ PaidQ N (e.f n) := by
  unfold PaidQ
  rw [←emb_Q]
  exact cofinal_cap_exact e co ml tr _

theorem cofinal_Q_formula {M N : Structure} (e : Emb M N) (co : Cofinal e)
    (ml : MonotoneLength N) (tr : TransOrder N) (n : M.Carrier) :
    Holds M (fun _ => n) payQFormula ↔ Holds N (fun _ => e.f n) payQFormula := by
  rw [paidQ_formula_exact,paidQ_formula_exact]
  exact cofinal_Q_exact e co ml tr n

/-- Actual universal-open length monotonicity matrix. -/
def lenMonoMatrix : ATG.BinaryPVOpenInduction.OpenFormula 2 :=
  .imp (.le (.var 0) (.var 1)) (.le (len (.var 0)) (len (.var 1)))

theorem mono_formula_sem (M : Structure) :
    (∀ ρ : Env M 2, Holds M ρ (embedOpen lenMonoMatrix)) ↔
      MonotoneLength M := by
  constructor
  · intro h a b hab
    exact h ![a,b] hab
  · intro h ρ h0
    exact h (ρ 0) (ρ 1) h0

theorem mono_actual_standard :
    ∀ ρ : Env standardStructure 2, Holds standardStructure ρ (embedOpen lenMonoMatrix) := by
  apply (mono_formula_sem standardStructure).mpr
  intro a b h
  exact Nat.size_le_size h

/-- Actual literal Q value at the standard numeric length n, not the
length of the smash of the entire formula code. -/
theorem Q_standard (n : Nat) :
    Q standardStructure n = (2:Nat)^(n.size*n.size) := by
  rfl

/-- Standard payment is literal: an explicit word of bitlength b+1.
This word need not be available in a nonstandard PV structure. -/
theorem standard_paid_cap (b : Nat) :
    PaidCap standardStructure b := by
  refine ⟨(2:Nat)^b,?_⟩
  change b ≤ ((2:Nat)^b).size
  rw [Nat.size_pow]
  exact Nat.le_succ _

theorem standard_paid_Q (n : Nat) :
    PaidQ standardStructure n := by
  apply standard_paid_cap (Q standardStructure n)

/-- A satisfied guard cannot force the literal nonpayment assertion
in standard arithmetic. This is the semantic obstruction to transferring
the anchored finite-diagram theorem to a standard-sound base. -/
theorem standard_guard_noPay_impossible {k : Nat} (δ : Form k)
    (n : Term k) (hδ : ∃ ρ : Env standardStructure k, Holds standardStructure ρ δ) :
    ¬ ∀ ρ : Env standardStructure k, Holds standardStructure ρ δ →
      ¬ PaidQ standardStructure (value standardStructure n ρ) := by
  intro h
  obtain ⟨ρ,hρ⟩:=hδ
  exact h ρ hρ (standard_paid_Q (value standardStructure n ρ))

/-- Higher existential-open reflection at *old* parameters, no
cofinality hypothesis. Payment itself is a literal unbounded ∃open claim. -/
theorem higher_paid_Q_exact {M N : Structure} (e : Emb M N)
    (reflect : ∀ n : M.Carrier,
      Holds N (fun _ => e.f n) payQFormula →
        Holds M (fun _ => n) payQFormula)
    (n : M.Carrier) : PaidQ M n ↔ PaidQ N (e.f n) := by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨e.f w,?_⟩
    rw [←emb_Q,←emb_length]
    exact (e.order _ _).mp hw
  · intro h
    exact (paidQ_formula_exact M n).mp
      (reflect n ((paidQ_formula_exact N (e.f n)).mpr h))

/-- Exact ordinary numerical kernel of the polynomial-cut counterexample.
The unbounded arithmetic model argument uses these explicit inequalities,
not a finite experiment. -/
theorem core_gap_values (t : Nat) (ht : 0<t) :
    Q standardStructure ((2:Nat)^(t-1)) = (2:Nat)^(t*t) := by
  rw [Q_standard,Nat.size_pow,show t-1+1=t by omega]

theorem core_gap_exceeds (t k : Nat) (ht : 0<t) (hk : k<t*t) :
    (2:Nat)^(t*t*k) < (Q standardStructure ((2:Nat)^(t*t)) : Nat) := by
  rw [Q_standard,Nat.size_pow]
  apply Nat.pow_lt_pow_right (by decide)
  have hpos : 0<t*t := Nat.mul_pos ht ht
  have h := Nat.mul_lt_mul_of_pos_left hk hpos
  calc
    t*t*k < t*t*(t*t) := h
    _ ≤ (t*t+1)*(t*t+1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)

#print axioms core_gap_values
#print axioms core_gap_exceeds
#print axioms standard_paid_cap
#print axioms standard_paid_Q
#print axioms standard_guard_noPay_impossible
#print axioms higher_paid_Q_exact
#print axioms paidCap_formula_exact
#print axioms paidQ_formula_exact
#print axioms emb_length
#print axioms emb_Q
#print axioms cofinal_cap_exact
#print axioms cofinal_Q_exact
#print axioms cofinal_Q_formula
#print axioms mono_formula_sem
#print axioms mono_actual_standard
#print axioms Q_standard
end
end ATG.QPayment2595
