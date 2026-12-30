import Std

/-!
Independent elaboration of the exact bounded syntax/semantic transfer
kernel, with formed symbol family as a parameter. The native adapter
instantiates the archived BinaryPV BForm/Coord. No axiom about model
existence or bounded elementarity is declared.
-/
namespace ATG.C2422
universe u
abbrev Args (A : Type u) (n : Nat) := Fin n → A
def extend {A : Type u} {n : Nat} (a : A) (x : Args A n) : Args A (n+1) := Fin.cases a x

variable (Code : Nat → Type u)
inductive Term (n : Nat) : Type u
  | var : Fin n → Term n
  | app {k : Nat} : Code k → (Fin k → Term n) → Term n

inductive OpenFormula (n : Nat)
  | falsum
  | eq (a b : Term Code n)
  | le (a b : Term Code n)
  | not (p : OpenFormula n)
  | and (p q : OpenFormula n)
  | or (p q : OpenFormula n)
  | imp (p q : OpenFormula n)

inductive BForm : Nat → Type u
  | openF {n : Nat} : OpenFormula Code n → BForm n
  | not {n : Nat} : BForm n → BForm n
  | and {n : Nat} : BForm n → BForm n → BForm n
  | or {n : Nat} : BForm n → BForm n → BForm n
  | imp {n : Nat} : BForm n → BForm n → BForm n
  | someLE {n : Nat} : Term Code n → BForm (n+1) → BForm n
  | allLE {n : Nat} : Term Code n → BForm (n+1) → BForm n

structure Model where
  Carrier : Type u
  func : {n : Nat} → Code n → Args Carrier n → Carrier
  le : Carrier → Carrier → Prop

variable {Code : Nat → Type u}

def value (M : Model Code) {n : Nat} : Term Code n → Args M.Carrier n → M.Carrier
  | .var i, x => x i
  | .app c ts, x => M.func c (fun i=>value M (ts i) x)

def openHolds (M : Model Code) {n : Nat} (x : Args M.Carrier n) : OpenFormula Code n → Prop
  | .falsum => False
  | .eq a b => value M a x = value M b x
  | .le a b => M.le (value M a x) (value M b x)
  | .not p => ¬openHolds M x p
  | .and p q => openHolds M x p ∧ openHolds M x q
  | .or p q => openHolds M x p ∨ openHolds M x q
  | .imp p q => openHolds M x p → openHolds M x q

def holds (M : Model Code) : {n : Nat} → Args M.Carrier n → BForm Code n → Prop
  | _, x, .openF p => openHolds M x p
  | _, x, .not p => ¬holds M x p
  | _, x, .and p q => holds M x p ∧ holds M x q
  | _, x, .or p q => holds M x p ∨ holds M x q
  | _, x, .imp p q => holds M x p → holds M x q
  | _, x, .someLE t p => ∃ y : M.Carrier, M.le y (value M t x) ∧ holds M (extend y x) p
  | _, x, .allLE t p => ∀ y : M.Carrier, M.le y (value M t x) → holds M (extend y x) p

structure Embedding (H A : Model Code) where
  emb : H.Carrier → A.Carrier
  injective : ∀ {a b}, emb a = emb b → a=b
  func : ∀ {n} (c : Code n) (x : Args H.Carrier n),
    emb (H.func c x) = A.func c (fun j=>emb (x j))
  le : ∀ a b, H.le a b ↔ A.le (emb a) (emb b)

theorem emb_extend {H A : Model Code} (E : Embedding H A) {n : Nat}
    (a : H.Carrier) (x : Args H.Carrier n) :
    (fun j=>E.emb (extend a x j)) = extend (E.emb a) (fun j=>E.emb (x j)) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem emb_value {H A : Model Code} (E : Embedding H A) {n : Nat}
    (t : Term Code n) (x : Args H.Carrier n) :
      E.emb (value H t x) = value A t (fun j=>E.emb (x j)) := by
  induction t with
  | var _ => rfl
  | app f ts ih =>
    simp only [value,E.func]
    congr 1
    funext i
    exact ih i

theorem emb_open {H A : Model Code} (E : Embedding H A) {n : Nat}
    (p : OpenFormula Code n) (x : Args H.Carrier n) :
    openHolds H x p ↔ openHolds A (fun j=>E.emb (x j)) p := by
  induction p with
  | falsum => rfl
  | eq a b =>
    simp only [openHolds,←emb_value E a x,←emb_value E b x]
    exact ⟨congrArg E.emb,E.injective⟩
  | le a b =>
    simp only [openHolds,←emb_value E a x,←emb_value E b x]
    exact E.le _ _
  | not p hp => simp only [openHolds,hp]
  | and p q hp hq | or p q hp hq | imp p q hp hq => simp only [openHolds,hp,hq]

def StrictAgreement {H A : Model Code} (E : Embedding H A) : Prop :=
  ∀ {n : Nat} (t : Term Code n) (p : OpenFormula Code (n+1)) (x : Args H.Carrier n),
    holds H x (.someLE t (.openF p)) ↔ holds A (fun j=>E.emb (x j)) (.someLE t (.openF p))

/-- Ambient interpretation of the standard fixed NP verifier existence.
A packed witness gives a projected quantified variable by a fixed term. -/
structure PackedVerifier (A : Model Code) {n : Nat}
    (t : Term Code n) (p : BForm Code (n+1)) where
  bound : Term Code n
  test : OpenFormula Code (n+1)
  project : Term Code (n+1)
  complete : ∀ x : Args A.Carrier n,holds A x (.someLE t p) →
    holds A x (.someLE bound (.openF test))
  correct : ∀ (x : Args A.Carrier n) (w : A.Carrier), A.le w (value A bound x) →
    openHolds A (extend w x) test →
    A.le (value A project (extend w x)) (value A t x) ∧
    holds A (extend (value A project (extend w x)) x) p

def BoundedVerifierClosure (A : Model Code) : Prop :=
  ∀ {n : Nat} (t : Term Code n) (p : BForm Code (n+1)), Nonempty (PackedVerifier A t p)

theorem exists_bounded_transfer {H A : Model Code} (E : Embedding H A)
    (hstrict : StrictAgreement E) {n : Nat} (t : Term Code n) (p : BForm Code (n+1))
    (hp : ∀ x : Args H.Carrier (n+1), holds H x p ↔ holds A (fun j=>E.emb (x j)) p)
    (V : PackedVerifier A t p) (x : Args H.Carrier n) :
    holds H x (.someLE t p) ↔ holds A (fun j=>E.emb (x j)) (.someLE t p) := by
  constructor
  · rintro ⟨y,hy,hpH⟩
    refine ⟨E.emb y,?_,?_⟩
    · rw [←emb_value E t x]; exact (E.le _ _).mp hy
    · rw [←emb_extend]; exact (hp _).mp hpH
  · intro h
    have hP := (hstrict V.bound V.test x).mpr (V.complete _ h)
    obtain ⟨w,hw,ht⟩ := hP
    have hWa : A.le (E.emb w) (value A V.bound (fun j=>E.emb (x j))) := by
      rw [←emb_value E V.bound x]; exact (E.le _ _).mp hw
    have hTa : openHolds A (extend (E.emb w) (fun j=>E.emb (x j))) V.test := by
      rw [←emb_extend]; exact (emb_open E V.test _).mp ht
    have hgood := V.correct (fun j=>E.emb (x j)) (E.emb w) hWa hTa
    let y := value H V.project (extend w x)
    have hy : E.emb y = value A V.project (extend (E.emb w) (fun j=>E.emb (x j))) := by
      rw [←emb_extend]; exact emb_value E V.project _
    refine ⟨y,?_,?_⟩
    · apply (E.le _ _).mpr
      rw [hy,emb_value E t x]; exact hgood.1
    · apply (hp _).mpr
      rw [emb_extend,hy]; exact hgood.2

theorem full_bounded_elementarity {H A : Model Code} (E : Embedding H A)
    (hstrict : StrictAgreement E) (hPH : BoundedVerifierClosure A)
    {n : Nat} (p : BForm Code n) :
    ∀ x : Args H.Carrier n, holds H x p ↔ holds A (fun j=>E.emb (x j)) p := by
  classical
  induction p with
  | openF p => exact emb_open E p
  | not p hp => intro x; simp only [holds,hp x]
  | and p q hp hq | or p q hp hq | imp p q hp hq => intro x; simp only [holds,hp x,hq x]
  | someLE t p hp => exact exists_bounded_transfer E hstrict t p hp (Classical.choice (hPH t p))
  | allLE t p hp =>
    have hnp : ∀ x : Args H.Carrier _, holds H x (.not p) ↔ holds A (fun j=>E.emb (x j)) (.not p) := by
      intro x; simp only [holds,hp x]
    have hE := exists_bounded_transfer E hstrict t (.not p) hnp (Classical.choice (hPH t (.not p)))
    intro x
    have dual (M : Model Code) (x : Args M.Carrier _) :
        holds M x (.allLE t p) ↔ ¬holds M x (.someLE t (.not p)) := by
      constructor
      · intro h he
        obtain ⟨a,ha,hn⟩ := he
        exact hn (h a ha)
      · intro h a ha
        exact Classical.byContradiction (fun hn=>h ⟨a,ha,hn⟩)
    exact (dual H x).trans ((not_congr (hE x)).trans (dual A _).symm)

theorem true_universal_bounded {H A : Model Code} (E : Embedding H A)
    (hstrict : StrictAgreement E) (hPH : BoundedVerifierClosure A)
    {n : Nat} (p : BForm Code n) (hA : ∀ x, holds A x p) :
      ∀ x, holds H x p :=
  fun x=>(full_bounded_elementarity E hstrict hPH p x).mpr (hA _)

#print axioms emb_value
#print axioms emb_open
#print axioms exists_bounded_transfer
#print axioms full_bounded_elementarity
#print axioms true_universal_bounded

end ATG.C2422
