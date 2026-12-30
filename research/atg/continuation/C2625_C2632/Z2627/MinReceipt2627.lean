import BinaryPVBoundedInduction
import Mathlib.Tactic.FinCases

namespace MinReceipt2627
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVProof ATG.BinaryPVBoundedInduction
open ATG.BinaryPVCut ATG.BinaryPVGrammarIndependence
noncomputable section

def lengthM (M : Structure) (x : M.Carrier) : M.Carrier :=
  M.func .len (fun _=>x)
def addM (M : Structure) (x y : M.Carrier) : M.Carrier :=
  M.func .add ![x,y]
def zeroM (M : Structure) : M.Carrier := M.func .zero Fin.elim0
def oneM (M : Structure) : M.Carrier :=
  M.func .succ (fun _=>zeroM M)
def halfM (M : Structure) (x : M.Carrier) : M.Carrier :=
  M.func .msp ![x,oneM M]

def accepts (M : Structure) (c : Code 2) (f p : M.Carrier) : Prop :=
  M.func c ![f,p] = oneM M

/-- Free variables [x, f, p0]; only one genuinely term-bounded
existential receipt, no Q cap and no hidden exponential marker. -/
def budgetForm (c : Code 2) : BForm 3 :=
  .someLE (.var 2) (.openF
    (.and (.eq (.app c ![.var 2,.var 0]) one)
      (.le (add (len (.var 0)) (len (.var 1))) (len (.var 3)))))

def Budget (M : Structure) (c : Code 2) (f p0 x : M.Carrier) : Prop :=
  ∃ p, M.le p p0 ∧ accepts M c f p ∧
    M.le (addM M (lengthM M p) (lengthM M x)) (lengthM M p0)

theorem budget_sem (M : Structure) (c : Code 2) (f p0 x : M.Carrier) :
    Holds M (extend x ![f,p0]) (bEmbed (budgetForm c)) ↔ Budget M c f p0 x := by
  rw [budgetForm, some_sem]
  unfold Budget accepts lengthM addM oneM zeroM
  simp only [bEmbed,embedOpen,Holds,value]
  apply exists_congr
  intro y
  let ρ := extend y (extend x ![f,p0])
  have hbound : extend x ![f,p0] 2 = p0 := rfl
  have hargs : (fun i : Fin 2 => value M ((![.var 2,.var 0] : Fin 2 → Term 4) i) ρ) =
      ![f,y] := by
    funext i
    fin_cases i <;> rfl
  have hadd : value M (add (len (.var 0)) (len (.var 1))) ρ =
      M.func .add ![M.func .len (fun _=>y),M.func .len (fun _=>x)] := by
    change M.func .add _ = _
    congr 1
    funext i
    fin_cases i <;> rfl
  have hlen : value M (len (.var 3)) ρ = M.func .len (fun _=>p0) := rfl
  rw [hbound]
  change (M.le y p0 ∧ (M.func c _ = value M one ρ) ∧
    M.le (value M (add (len (.var 0)) (len (.var 1))) ρ) (value M (len (.var 3)) ρ)) ↔ _
  rw [hargs,one_value,hadd,hlen]

def Parent {n : Nat} (p : BForm (n+1)) : Form (n+1) :=
  subst (Fin.cases (ms (.var 0) one) (fun j=>.var j.succ)) (bEmbed p)
def Pind {n : Nat} (p : BForm (n+1)) : Form n :=
  .imp (instanceOf (bEmbed p) z)
    (.imp (.all (.imp (Parent p) (bEmbed p))) (.all (bEmbed p)))

/-- Actual literal substitution semantics, not an unbounded PIND axiom. -/
theorem pind_sem (M : Structure) {n : Nat} (p : BForm (n+1)) (ρ : Env M n) :
    Holds M ρ (Pind p) ↔
      (Holds M (extend (zeroM M) ρ) (bEmbed p) →
       (∀ x, Holds M (extend (halfM M x) ρ) (bEmbed p) →
           Holds M (extend x ρ) (bEmbed p)) →
       ∀ x,Holds M (extend x ρ) (bEmbed p)) := by
  have hb : Holds M ρ (instanceOf (bEmbed p) z) ↔
      Holds M (extend (zeroM M) ρ) (bEmbed p) := by
    unfold zeroM
    rw [holds_instance,zero_value]
  have hp : ∀ x, Holds M (extend x ρ) (Parent p) ↔
      Holds M (extend (halfM M x) ρ) (bEmbed p) := by
    intro x
    unfold Parent halfM oneM zeroM
    rw [holds_subst,parent_env]
  simp only [Pind,Holds,hb,hp]

theorem actual_budget_boundary (M : Structure) (c : Code 2) (f p0 : M.Carrier)
    (hPIND : Holds M ![f,p0] (Pind (budgetForm c)))
    (hb : Budget M c f p0 (zeroM M))
    (he : ¬ Budget M c f p0 p0) :
    ∃ x, Budget M c f p0 (halfM M x) ∧ ¬ Budget M c f p0 x := by
  classical
  have h := (pind_sem M (budgetForm c) ![f,p0]).mp hPIND
  by_contra hn
  have hb' := (budget_sem M c f p0 _).mpr hb
  have hs : ∀ x, Holds M (extend (halfM M x) ![f,p0]) (bEmbed (budgetForm c)) →
      Holds M (extend x ![f,p0]) (bEmbed (budgetForm c)) := by
    intro x hx
    apply (budget_sem M c f p0 x).mpr
    by_contra hbad
    exact hn ⟨x,(budget_sem M c f p0 _).mp hx,hbad⟩
  exact he ((budget_sem M c f p0 p0).mp (h hb' hs p0))

def LT (M : Structure) (a b : M.Carrier) : Prop :=
  M.le a b ∧ a≠b

/-- These are true universal-open properties of actual binary length,
addition and half. Their arbitrary-model use is explicit.
Even if receipts are not uniformly bounded, a single witness pays the search. -/
structure LengthLaws (M : Structure) : Prop where
  tighter : ∀ q x p0 r,
    M.le (addM M (lengthM M q) (lengthM M (halfM M x))) (lengthM M p0) →
    ¬ M.le (addM M (lengthM M q) (lengthM M x)) (lengthM M p0) →
    LT M (lengthM M r) (lengthM M q) →
    M.le (addM M (lengthM M r) (lengthM M x)) (lengthM M p0)
  shorterBound : ∀ q p0 r,M.le q p0 →
    LT M (lengthM M r) (lengthM M q) → M.le r p0

theorem minimum_from_boundary (M : Structure) (c : Code 2) (f p0 : M.Carrier)
    (laws : LengthLaws M)
    (h : ∃ x, Budget M c f p0 (halfM M x) ∧ ¬ Budget M c f p0 x) :
    ∃ q, accepts M c f q ∧ ∀ r, accepts M c f r →
      ¬ LT M (lengthM M r) (lengthM M q) := by
  obtain ⟨x,⟨q,hq,ha,hb⟩,hn⟩ := h
  have ht : ¬M.le (addM M (lengthM M q) (lengthM M x)) (lengthM M p0) := by
    intro hsmall
    exact hn ⟨q,hq,ha,hsmall⟩
  refine ⟨q,ha,?_⟩
  intro r hr hs
  exact hn ⟨r,laws.shorterBound q p0 r hq hs,hr,
    laws.tighter q x p0 r hb ht hs⟩

theorem actual_minimum_receipt (M : Structure) (c : Code 2) (f p0 : M.Carrier)
    (laws : LengthLaws M)
    (hPIND : Holds M ![f,p0] (Pind (budgetForm c)))
    (hb : Budget M c f p0 (zeroM M))
    (he : ¬ Budget M c f p0 p0) :
    ∃ q, accepts M c f q ∧ ∀ r, accepts M c f r →
      ¬ LT M (lengthM M r) (lengthM M q) :=
  minimum_from_boundary M c f p0 laws (actual_budget_boundary M c f p0 hPIND hb he)

theorem standard_length_laws : LengthLaws standardStructure := by
  constructor
  · intro q x p0 r h h' hr
    change Nat at q x p0 r
    change q.size+(msp x 1).size≤p0.size at h
    change ¬ q.size+x.size≤p0.size at h'
    change r.size≤q.size ∧ r.size≠q.size at hr
    change r.size+x.size≤p0.size
    by_cases hx:x=0
    · subst x
      exact False.elim (h' h)
    · have hs := size_half x hx
      omega
  · intro q p0 r h hr
    change Nat at q p0 r
    change q≤p0 at h
    change r.size≤q.size ∧ r.size≠q.size at hr
    change r≤p0
    by_contra hn
    have h0 : p0≤r := by omega
    have hsize := Nat.size_le_size (Nat.le_trans h h0)
    omega

#print axioms standard_length_laws
#print axioms budget_sem
#print axioms pind_sem
#print axioms actual_budget_boundary
#print axioms minimum_from_boundary
#print axioms actual_minimum_receipt
end
end MinReceipt2627
