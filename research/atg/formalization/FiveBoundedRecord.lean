import FiveSquaringRecord
import MonotoneTV0
import PaperINativeFormula
import PowerGrammarHorizon

/-! Real literal bounded arithmetic for a flat F5 polynomial squaring certificate.
All cells store one of five residues as an exactly-one bit group. A *single*
difference accumulator computes the coefficient of r_i^2-q_i f via bounded
schoolbook convolution; no oracle for polynomial equality or exponentiation. -/
namespace ATG.FiveBoundedRecord
open ATG.TwoSorted ATG.MonotoneTV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.FivePowerQuotient ATG.FiveSquaringRecord Polynomial
open scoped BigOperators
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
namespace Syn
open PaperI.NativeFormula
def N := free 1
def D := free 0
def DD := add D D
def addr (t i j k : E) : E := fun z => pairT (pairT (pairT (t z) (i z)) (j z)) (k z)
def mark (t i j k v : E) : P := fun z => .bit (pairT (addr t i j k z) (v z)) 0
def R (i j v : E) := mark zero i j zero v
def Q (i j v : E) := mark one i j zero v
def F (j v : E) := mark (numeral 2) zero j zero v
def A (i j k v : E) := mark (numeral 3) i j k v
def full : P := all (numeral 3) fun t=> all (succ N) fun i=>all DD fun j=>all (succ DD) fun k=>
  existsN (numeral 4) fun v => all (numeral 4) fun w=>iff (mark t i j k w) (eq w v)
def shape : P := and (lt zero D) (and
  (all (succ N) fun i=>all DD fun j=>imp (le D j) (and (R i j zero) (Q i j zero)))
  (and (F D one) (all DD fun j=>imp (lt D j) (F j zero))))
def terminal : P := and (R (succ N) zero (numeral 2))
  (all DD fun j=>imp (lt zero j) (R (succ N) j zero))
def sameMod (a b : E) : P := existsN (numeral 4) fun z => existsN (numeral 4) fun u =>
  existsN (numeral 4) fun v => and (eq a (add z (mul (numeral 5) u))) (eq b (add z (mul (numeral 5) v)))
def localStep (i j k l : E) : P :=
  existsN (numeral 4) fun a => existsN (numeral 4) fun b =>
  existsN (numeral 4) fun c => existsN (numeral 4) fun e =>
  existsN (numeral 4) fun u => existsN (numeral 4) fun v =>
    and (R i k a) (and (R i l b) (and (Q i k c) (and (F l e)
    (and (A i j k u) (and (A i j (succ k) v)
      (sameMod (add u (mul a b)) (add v (mul c e))))))))
def step : P := all N fun i=>all DD fun j=>and (A i j zero zero)
  (and (existsN (numeral 4) fun v=>and (A i j (succ j) v) (R (succ i) j v))
    (all j fun k=>all j fun l=>imp (eq (add k l) j) (localStep i j k l)))
def check : Formula := and full (and shape (and terminal step)) 0
end Syn

def addrN (t i j k : Nat) := pairN (pairN (pairN t i) j) k
def Cell (W : List Bool) (t i j k v : Nat) := rawBit (pairN (addrN t i j k) v) W
def R (W : List Bool) (i j v : Nat) := Cell W 0 i j 0 v
def Q (W : List Bool) (i j v : Nat) := Cell W 1 i j 0 v
def F (W : List Bool) (j v : Nat) := Cell W 2 0 j 0 v
def A (W : List Bool) (i j k v : Nat) := Cell W 3 i j k v

def Full (n d : Nat) (W : List Bool) : Prop :=
  ∀ t≤3, ∀ i≤n+1, ∀ j≤d+d, ∀ k≤d+d+1,
    ∃ v≤4, ∀ r≤4, Cell W t i j k r ↔ r=v
def Shape (n d : Nat) (W : List Bool) : Prop :=
  0<d ∧ (∀ i≤n+1, ∀ j≤d+d, d≤j → R W i j 0 ∧ Q W i j 0) ∧
  F W d 1 ∧ ∀ j≤d+d, d<j → F W j 0
def Terminal (n d : Nat) (W : List Bool) : Prop :=
  R W (n+1) 0 2 ∧ ∀ j≤d+d, 0<j → R W (n+1) j 0
def SameMod (a b : Nat) : Prop := ∃ z≤4, ∃ u≤4, ∃ v≤4, a=z+5*u ∧ b=z+5*v
def LocalStep (W : List Bool) (i j k l : Nat) : Prop :=
  ∃ a≤4, ∃ b≤4, ∃ c≤4, ∃ e≤4, ∃ u≤4, ∃ v≤4,
    R W i k a ∧ R W i l b ∧ Q W i k c ∧ F W l e ∧ A W i j k u ∧
    A W i j (k+1) v ∧ SameMod (u+a*b) (v+c*e)
def Steps (n d : Nat) (W : List Bool) : Prop :=
  ∀ i≤n, ∀ j≤d+d, A W i j 0 0 ∧
    (∃ v≤4, A W i j (j+1) v ∧ R W (i+1) j v) ∧
    ∀ k≤j, ∀ l≤j, k+l=j → LocalStep W i j k l
def Check (n d : Nat) (W : List Bool) : Prop := Full n d W ∧ Shape n d W ∧ Terminal n d W ∧ Steps n d W

def env (n d : Nat) : NEnv stdModel := fun j => if j=0 then d else n

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem formula_standard (n d : Nat) (W : List Bool) :
    Eval stdModel (env n d) (fun _=>W) Syn.check ↔ Check n d W := by
  unfold Syn.check Syn.full Syn.shape Syn.terminal Syn.step Syn.localStep Syn.sameMod
    Syn.R Syn.Q Syn.F Syn.A Syn.mark Syn.addr Syn.N Syn.DD Syn.D Check Full Shape Terminal Steps LocalStep SameMod
    R Q F A Cell addrN
  simp only [PaperI.NativeFormula.and,PaperI.NativeFormula.all,PaperI.NativeFormula.existsN,
    PaperI.NativeFormula.iff,PaperI.NativeFormula.imp,PaperI.NativeFormula.lt,
    PaperI.NativeFormula.le,PaperI.NativeFormula.eq,PaperI.NativeFormula.free,
    PaperI.NativeFormula.succ,PaperI.NativeFormula.add,PaperI.NativeFormula.mul,
    PaperI.NativeFormula.zero,PaperI.NativeFormula.one,PaperI.NativeFormula.numeral, Eval,
    eval_pair]
  simp [evalTerm,stdModel,push,env,PaperI.NativeFormula.natTerm,Nat.lt_iff_le_and_ne]
  simp only [iff_iff_implies_and_implies]
  simp

#print axioms formula_standard
end ATG.FiveBoundedRecord

namespace ATG.FiveBoundedRecord
open ATG.FivePowerQuotient Polynomial
open scoped BigOperators
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section
def readCell (W : List Bool) (t i j k : Nat) : Nat := by
  classical
  exact if h : ∃ v≤4, ∀ r≤4, Cell W t i j k r ↔ r=v then Classical.choose h else 0

theorem read_spec {n d : Nat} {W : List Bool} (h : Full n d W)
    {t i j k : Nat} (ht : t≤3) (hi : i≤n+1) (hj : j≤d+d) (hk : k≤d+d+1) :
    readCell W t i j k≤4 ∧ ∀ v≤4, Cell W t i j k v ↔ v=readCell W t i j k := by
  unfold readCell
  rw [dif_pos (h t ht i hi j hj k hk)]
  exact Classical.choose_spec (h t ht i hi j hj k hk)

def rVal (W : List Bool) (i j : Nat) : F5 := readCell W 0 i j 0
def qVal (W : List Bool) (i j : Nat) : F5 := readCell W 1 i j 0
def fVal (W : List Bool) (j : Nat) : F5 := readCell W 2 0 j 0
def aVal (W : List Bool) (i j k : Nat) : F5 := readCell W 3 i j k

theorem mark_value {n d : Nat} {W : List Bool} (h : Full n d W)
    {t i j k v : Nat} (ht : t≤3) (hi : i≤n+1) (hj : j≤d+d) (hk : k≤d+d+1)
    (hv : v≤4) (hc : Cell W t i j k v) :
    (readCell W t i j k : F5)=(v:F5) := by
  rw [( (read_spec h ht hi hj hk).2 v hv).mp hc]

theorem sameMod_cast {a b : Nat} (h : SameMod a b) : (a:F5)=(b:F5) := by
  obtain ⟨z,hz,u,hu,v,hv,ha,hb⟩ := h
  rw [ha,hb]
  push_cast
  have hz5 : (5:F5)=0 := by decide
  simp [hz5]

theorem actual_step {n d : Nat} {W : List Bool} (h : Check n d W)
    {i j k l : Nat} (hi : i≤n) (hj : j≤d+d) (hk : k≤j) (hl : l≤j) (hkl : k+l=j) :
    aVal W i j (k+1) =
       aVal W i j k + (rVal W i k)*(rVal W i l) - (qVal W i k)*(fVal W l) := by
  obtain ⟨a,ha,b,hb,c,hc,e,he,u,hu,v,hv,ar,br,cr,ef,ua,va,hm⟩ :=
    (h.2.2.2 i hi j hj).2.2 k hk l hl hkl
  have ee := sameMod_cast hm
  push_cast at ee
  unfold aVal rVal qVal fVal
  rw [mark_value h.1 (by decide : 3≤3) (by omega) hj (by omega) hv va,
      mark_value h.1 (by decide : 3≤3) (by omega) hj (by omega) hu ua,
      mark_value h.1 (by decide : 0≤3) (by omega) (by omega) (by omega) ha ar,
      mark_value h.1 (by decide : 0≤3) (by omega) (by omega) (by omega) hb br,
      mark_value h.1 (by decide : 1≤3) (by omega) (by omega) (by omega) hc cr,
      mark_value h.1 (by decide : 2≤3) (by omega) (by omega) (by omega) he ef]
  exact (eq_sub_iff_add_eq).mpr ee.symm

def polyOf (d : Nat) (f : Nat→F5) : F5[X] :=
  ∑ j ∈ Finset.range (d+1), monomial j (f j)

theorem coeff_polyOf (d : Nat) (f : Nat→F5) (j : Nat) :
    (polyOf d f).coeff j = if j≤d then f j else 0 := by
  classical
  unfold polyOf
  rw [finset_sum_coeff]
  by_cases hj : j≤d
  · rw [if_pos hj,Finset.sum_eq_single j]
    · simp
    · intro b hb hne
      simp [coeff_monomial,hne,Ne.symm hne]
    · intro h
      exfalso
      exact h (Finset.mem_range.mpr (by omega))
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro b hb
    have hne : b ≠ j := by
      have hh := Finset.mem_range.mp hb
      omega
    simp [coeff_monomial,hne,Ne.symm hne]

theorem degree_polyOf (d : Nat) (f : Nat→F5) :
    (polyOf d f).natDegree≤d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  rw [coeff_polyOf,if_neg (by omega)]

theorem coeff_r {n d : Nat} {W : List Bool} (h : Check n d W) {i j : Nat}
    (hi : i≤n+1) (hj : j≤d+d) :
    (polyOf d (rVal W i)).coeff j=rVal W i j := by
  rw [coeff_polyOf]
  split
  · rfl
  · rename_i hn
    have hb := (h.2.1.2.1 i hi j hj (by omega)).1
    have hh := mark_value h.1 (by decide : 0≤3) hi hj (by omega) (by decide : 0≤4) hb
    simpa [rVal] using hh.symm

theorem coeff_q {n d : Nat} {W : List Bool} (h : Check n d W) {i j : Nat}
    (hi : i≤n+1) (hj : j≤d+d) :
    (polyOf d (qVal W i)).coeff j=qVal W i j := by
  rw [coeff_polyOf]
  split
  · rfl
  · rename_i hn
    have hb := (h.2.1.2.1 i hi j hj (by omega)).2
    have hh := mark_value h.1 (by decide : 1≤3) hi hj (by omega) (by decide : 0≤4) hb
    simpa [qVal] using hh.symm

theorem coeff_f {n d : Nat} {W : List Bool} (h : Check n d W) {j : Nat}
    (hj : j≤d+d) :
    (polyOf d (fVal W)).coeff j=fVal W j := by
  rw [coeff_polyOf]
  split
  · rfl
  · rename_i hn
    have hb := h.2.1.2.2.2 j hj (by omega)
    have hh := mark_value h.1 (by decide : 2≤3) (Nat.zero_le _) hj (by omega) (by decide : 0≤4) hb
    simpa [fVal] using hh.symm

theorem modulus_degree_exact {n d : Nat} {W : List Bool} (h : Check n d W) :
    (polyOf d (fVal W)).natDegree=d := by
  apply natDegree_eq_of_le_of_coeff_ne_zero (degree_polyOf d (fVal W))
  rw [coeff_polyOf,if_pos le_rfl]
  have hh := mark_value h.1 (by decide : 2≤3) (Nat.zero_le _) (by omega : d≤d+d)
    (by omega) (by decide : 1≤4) h.2.1.2.2.1
  change fVal W d=1 at hh
  rw [hh]
  norm_num

theorem accumulator_prefix {n d : Nat} {W : List Bool} (h : Check n d W)
    {i j : Nat} (hi : i≤n) (hj : j≤d+d) (k : Nat) (hk : k≤j+1) :
    aVal W i j k = ∑ l ∈ Finset.range k,
      ((rVal W i l)*(rVal W i (j-l))-(qVal W i l)*(fVal W (j-l))) := by
  induction k with
  | zero =>
    have hh := mark_value h.1 (by decide : 3≤3) (by omega : i≤n+1) hj
      (by omega) (by decide : 0≤4) (h.2.2.2 i hi j hj).1
    simpa [aVal] using hh
  | succ k ih =>
    rw [Finset.sum_range_succ,actual_step h hi hj (by omega : k≤j)
      (Nat.sub_le j k) (by omega : k+(j-k)=j),ih (by omega)]
    ring

theorem decoded_step {n d : Nat} {W : List Bool} (h : Check n d W) {i : Nat}
    (hi : i≤n) :
    (polyOf d (rVal W i))^2 =
      polyOf d (rVal W (i+1)) + polyOf d (qVal W i)*polyOf d (fVal W) := by
  ext j
  by_cases hj : j≤d+d
  · obtain ⟨v,hv,ha,hr⟩ := (h.2.2.2 i hi j hj).2.1
    have hv1 := mark_value h.1 (by decide : 3≤3) (by omega : i≤n+1) hj (by omega) hv ha
    have hv2 := mark_value h.1 (by decide : 0≤3) (by omega : i+1≤n+1) hj (by omega) hv hr
    have he : aVal W i j (j+1)=rVal W (i+1) j := hv1.trans hv2.symm
    rw [accumulator_prefix h hi hj _ (by omega),Finset.sum_sub_distrib] at he
    rw [pow_two,coeff_add,coeff_mul,coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l=> (polyOf d (rVal W i)).coeff k * (polyOf d (rVal W i)).coeff l)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l=> (polyOf d (qVal W i)).coeff k * (polyOf d (fVal W)).coeff l)]
    rw [coeff_r h (by omega) hj]
    have hsum1 : (∑ x ∈ Finset.range (j+1), (polyOf d (rVal W i)).coeff x *
        (polyOf d (rVal W i)).coeff (j-x)) =
        ∑ x ∈ Finset.range (j+1), rVal W i x*rVal W i (j-x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx' := Finset.mem_range.mp hx
      rw [coeff_r h (by omega) (by omega),coeff_r h (by omega) (by omega)]
    have hsum2 : (∑ x ∈ Finset.range (j+1), (polyOf d (qVal W i)).coeff x *
        (polyOf d (fVal W)).coeff (j-x)) =
        ∑ x ∈ Finset.range (j+1), qVal W i x*fVal W (j-x) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hx' := Finset.mem_range.mp hx
      rw [coeff_q h (by omega) (by omega),coeff_f h (by omega)]
    rw [hsum1,hsum2]
    exact sub_eq_iff_eq_add.mp he
  · have hdR := degree_polyOf d (rVal W i)
    have hdR' := degree_polyOf d (rVal W (i+1))
    have hdQ := degree_polyOf d (qVal W i)
    have hdF := degree_polyOf d (fVal W)
    rw [pow_two,coeff_add,
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add hdR hdR)) (by omega)),
      coeff_eq_zero_of_natDegree_lt (by omega : (polyOf d (rVal W (i+1))).natDegree<j),
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add hdQ hdF)) (by omega)),add_zero]

theorem decoded_terminal {n d : Nat} {W : List Bool} (h : Check n d W) :
    polyOf d (rVal W (n+1)) = C 2 := by
  ext j
  rw [coeff_polyOf,coeff_C]
  by_cases hj : j≤d
  · rw [if_pos hj]
    by_cases h0 : j=0
    · subst j
      simp
      have hv := mark_value h.1 (by decide : 0≤3) (Nat.le_refl (n+1)) (Nat.zero_le _)
        (Nat.zero_le _) (by decide : 2≤4) h.2.2.1.1
      exact hv
    · rw [if_neg h0]
      exact mark_value h.1 (by decide : 0≤3) (Nat.le_refl (n+1)) (by omega)
        (Nat.zero_le _) (by decide : 0≤4) (h.2.2.1.2 j (by omega) (by omega))
  · rw [if_neg hj,if_neg (by omega : j≠0)]

theorem check_degree_lower {n d : Nat} {W : List Bool} (h : Check n d W) :
    2^(n+1)≤d := by
  let f := polyOf d (fVal W)
  let r (i : Nat) : AdjoinRoot f := AdjoinRoot.mk f (polyOf d (rVal W i))
  have hz : AdjoinRoot.mk f f=0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  have hs (i : Nat) (hi : i≤n) : r (i+1)=(r i)^2 := by
    have he := congrArg (AdjoinRoot.mk f) (decoded_step h hi)
    rw [map_pow,map_add,map_mul] at he
    change (r i)^2 = r (i+1) + AdjoinRoot.mk f (polyOf d (qVal W i)) * AdjoinRoot.mk f f at he
    rw [hz,mul_zero,add_zero] at he
    exact he.symm
  have hp (i : Nat) (hi : i≤n+1) : r i = (r 0)^(2^i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [hs i (by omega),ih (by omega),← pow_mul,pow_succ]
  have ht : r (n+1)=2 := by
    unfold r
    rw [decoded_terminal h,AdjoinRoot.mk_C,map_ofNat]
  have hd : f.natDegree=d := modulus_degree_exact h
  have hr : (r 0)^(2^(n+1))=2 := (hp _ le_rfl).symm.trans ht
  have hh := quotient_degree_lower (f:=f) (by rw [hd]; exact h.2.1.1) (n+1) (r 0) (Or.inl hr)
  simpa [hd] using hh

#print axioms read_spec
#print axioms mark_value
#print axioms sameMod_cast
#print axioms actual_step
#print axioms coeff_polyOf
#print axioms degree_polyOf
#print axioms coeff_r
#print axioms coeff_q
#print axioms coeff_f
#print axioms modulus_degree_exact
#print axioms accumulator_prefix
#print axioms decoded_step
#print axioms decoded_terminal
#print axioms check_degree_lower
end
end ATG.FiveBoundedRecord
