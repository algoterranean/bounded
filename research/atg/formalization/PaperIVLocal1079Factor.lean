import PaperIVLocal1079Minimal

/-! Literal bounded nonconstant-factor certificate for the supplied modulus.
A universal quantifier over this actual certificate records the no-factor
condition. The countermodel argument will not need irreducibility to exclude
a point: the weaker quotient certificate alone is already too big. -/
namespace ATG.PaperIVLocal1079
open ATG.FiveBoundedRecord ATG.FivePowerQuotient Polynomial
open ATG.TwoSorted ATG.MonotoneTV0 ATG.NonstandardStrings ATG.CanonicalStrings
open scoped BigOperators
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
namespace FactorSyn
open PaperI.NativeFormula
open ATG.FiveBoundedRecord.Syn (D DD addr R Q A sameMod full)
def target (j v : E) : P := fun z => .bit (pairT (addr (numeral 2) zero j zero z) (v z)) 1
def positive : P := and
  (existsN D fun j=>existsN (numeral 4) fun v=>and (lt zero j) (and (lt zero v) (R zero j v)))
  (existsN D fun j=>existsN (numeral 4) fun v=>and (lt zero j) (and (lt zero v) (Q zero j v)))
def shape : P := all DD fun j=>imp (lt D j) (and (R zero j zero) (Q zero j zero))
def loc (j k l : E) : P :=
  existsN (numeral 4) fun a=>existsN (numeral 4) fun b=>
  existsN (numeral 4) fun u=>existsN (numeral 4) fun v=>
  and (R zero k a) (and (Q zero l b) (and (A zero j k u) (and (A zero j (succ k) v)
    (sameMod (add u (mul a b)) v))))
def steps : P := all DD fun j=>and (A zero j zero zero)
  (and (existsN (numeral 4) fun v=>and (A zero j (succ j) v) (target j v))
    (all j fun k=>all j fun l=>imp (eq (add k l) j) (loc j k l)))
def check : Formula := and full (and positive (and shape steps)) 0
end FactorSyn

def FactorPositive (d : Nat) (Z : List Bool) : Prop :=
  (∃ j≤d, ∃ v≤4, 0<j ∧ 0<v ∧ R Z 0 j v) ∧
  (∃ j≤d, ∃ v≤4, 0<j ∧ 0<v ∧ Q Z 0 j v)
def FactorShape (d : Nat) (Z : List Bool) : Prop :=
  ∀ j≤d+d, d<j → R Z 0 j 0 ∧ Q Z 0 j 0
def FactorLocal (Z : List Bool) (j k l : Nat) : Prop :=
  ∃ a≤4, ∃ b≤4, ∃ u≤4, ∃ v≤4,
    R Z 0 k a ∧ Q Z 0 l b ∧ A Z 0 j k u ∧ A Z 0 j (k+1) v ∧ SameMod (u+a*b) v
def FactorSteps (d : Nat) (W Z : List Bool) : Prop :=
  ∀ j≤d+d, A Z 0 j 0 0 ∧
    (∃ v≤4,A Z 0 j (j+1) v ∧ F W j v) ∧
    ∀ k≤j, ∀ l≤j,k+l=j → FactorLocal Z j k l
def FactorCheck (n d : Nat) (W Z : List Bool) : Prop :=
  Full n d Z ∧ FactorPositive d Z ∧ FactorShape d Z ∧ FactorSteps d W Z

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
theorem factor_formula_standard (n d : Nat) (W Z : List Bool) :
    Eval stdModel (env n d) (geoSEnv Z W) FactorSyn.check ↔ FactorCheck n d W Z := by
  unfold FactorSyn.check FactorSyn.positive FactorSyn.shape FactorSyn.steps FactorSyn.loc FactorSyn.target
    ATG.FiveBoundedRecord.Syn.full ATG.FiveBoundedRecord.Syn.R ATG.FiveBoundedRecord.Syn.Q
    ATG.FiveBoundedRecord.Syn.A ATG.FiveBoundedRecord.Syn.sameMod ATG.FiveBoundedRecord.Syn.mark
    ATG.FiveBoundedRecord.Syn.addr ATG.FiveBoundedRecord.Syn.N ATG.FiveBoundedRecord.Syn.DD ATG.FiveBoundedRecord.Syn.D
    FactorCheck FactorPositive FactorShape FactorSteps FactorLocal Full R Q F A Cell addrN SameMod
  simp only [PaperI.NativeFormula.and,PaperI.NativeFormula.all,PaperI.NativeFormula.existsN,
    PaperI.NativeFormula.iff,PaperI.NativeFormula.imp,PaperI.NativeFormula.lt,
    PaperI.NativeFormula.eq,PaperI.NativeFormula.free,
    PaperI.NativeFormula.succ,PaperI.NativeFormula.add,PaperI.NativeFormula.mul,
    PaperI.NativeFormula.zero,PaperI.NativeFormula.one,PaperI.NativeFormula.numeral,Eval,eval_pair]
  simp [evalTerm,stdModel,push,env,geoSEnv,PaperI.NativeFormula.natTerm,Nat.lt_iff_le_and_ne]
  simp only [iff_iff_implies_and_implies]
  simp

noncomputable section
def facU (d : Nat) (Z : List Bool) := polyOf d (rVal Z 0)
def facV (d : Nat) (Z : List Bool) := polyOf d (qVal Z 0)

theorem factor_positive {n d : Nat} {W Z : List Bool} (h : FactorCheck n d W Z) :
    0<(facU d Z).natDegree ∧ 0<(facV d Z).natDegree := by
  obtain ⟨⟨j,hj,v,hv,hj0,hv0,ha⟩,⟨k,hk,w,hw,hk0,hw0,hb⟩⟩ := h.2.1
  constructor
  · have he : (facU d Z).coeff j=(v:F5) := by
      unfold facU
      rw [coeff_polyOf,if_pos hj]
      exact mark_value h.1 (by omega : 0≤3) (by omega : 0≤n+1) (by omega : j≤d+d) (by omega : 0≤d+d+1) hv ha
    have hn : (v:F5)≠0 := by
      intro hz
      exact (show ¬5∣v by intro hh; have := Nat.le_of_dvd hv0 hh; omega)
        ((ZMod.natCast_eq_zero_iff v 5).mp hz)
    exact hj0.trans_le (le_natDegree_of_ne_zero (by rw [he]; exact hn))
  · have he : (facV d Z).coeff k=(w:F5) := by
      unfold facV
      rw [coeff_polyOf,if_pos hk]
      exact mark_value h.1 (by omega : 1≤3) (by omega : 0≤n+1) (by omega : k≤d+d) (by omega : 0≤d+d+1) hw hb
    have hn : (w:F5)≠0 := by
      intro hz
      exact (show ¬5∣w by intro hh; have := Nat.le_of_dvd hw0 hh; omega)
        ((ZMod.natCast_eq_zero_iff w 5).mp hz)
    exact hk0.trans_le (le_natDegree_of_ne_zero (by rw [he]; exact hn))

theorem coeff_fac {n d : Nat} {W Z : List Bool} (h : FactorCheck n d W Z)
    {j : Nat} (hj : j≤d+d) :
    (facU d Z).coeff j=rVal Z 0 j ∧ (facV d Z).coeff j=qVal Z 0 j := by
  unfold facU facV
  rw [coeff_polyOf,coeff_polyOf]
  by_cases hd : j≤d
  · simp [hd]
  · rw [if_neg hd,if_neg hd]
    obtain ⟨h1,h2⟩ := h.2.2.1 j hj (by omega)
    exact ⟨(mark_value h.1 (by omega : 0≤3) (by omega : 0≤n+1) hj (by omega) (by omega : 0≤4) h1).symm,
      (mark_value h.1 (by omega : 1≤3) (by omega : 0≤n+1) hj (by omega) (by omega : 0≤4) h2).symm⟩

theorem factor_accum {n d : Nat} {W Z : List Bool} (h : FactorCheck n d W Z)
    {j : Nat} (hj : j≤d+d) (k : Nat) (hk : k≤j+1) :
    aVal Z 0 j k = ∑ l ∈ Finset.range k, rVal Z 0 l*qVal Z 0 (j-l) := by
  induction k with
  | zero =>
    simpa [aVal] using mark_value h.1 (by omega : 3≤3) (by omega : 0≤n+1) hj
      (by omega : 0≤d+d+1) (by omega : 0≤4) (h.2.2.2 j hj).1
  | succ k ih =>
    obtain ⟨a,ha,b,hb,u,hu,v,hv,ar,br,ua,va,hm⟩ :=
      (h.2.2.2 j hj).2.2 k (by omega) (j-k) (by omega) (by omega)
    have ee := sameMod_cast hm
    push_cast at ee
    have hav := mark_value h.1 (by omega : 3≤3) (by omega : 0≤n+1) hj (by omega : k+1≤d+d+1) hv va
    have hau := mark_value h.1 (by omega : 3≤3) (by omega : 0≤n+1) hj (by omega : k≤d+d+1) hu ua
    have har := mark_value h.1 (by omega : 0≤3) (by omega : 0≤n+1) (by omega : k≤d+d) (by omega) ha ar
    have hbq := mark_value h.1 (by omega : 1≤3) (by omega : 0≤n+1) (by omega : j-k≤d+d) (by omega) hb br
    rw [Finset.sum_range_succ,← ih (by omega)]
    unfold aVal rVal qVal
    rw [hav,hau,har,hbq]
    exact ee.symm

theorem factor_product {n d : Nat} {W P Z : List Bool} (h : GeoCheck n d W P)
    (hc : FactorCheck n d W Z) :
    facU d Z*facV d Z=flatModulus d W := by
  ext j
  by_cases hj : j≤d+d
  · obtain ⟨v,hv,ha,hf⟩ := (hc.2.2.2 j hj).2.1
    have hacc := mark_value hc.1 (by omega : 3≤3) (by omega : 0≤n+1) hj (by omega : j+1≤d+d+1) hv ha
    have hval := mark_value h.1 (by omega : 2≤3) (by omega : 0≤n+1) hj (by omega) hv hf
    have he : aVal Z 0 j (j+1)=fVal W j := hacc.trans hval.symm
    rw [factor_accum hc hj _ le_rfl] at he
    unfold flatModulus
    rw [coeff_f (geo_to_original h) hj,←he,coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=> (facU d Z).coeff a*(facV d Z).coeff b)]
    apply Finset.sum_congr rfl
    intro k hk
    have hh := Finset.mem_range.mp hk
    rw [(coeff_fac hc (by omega : k≤d+d)).1,(coeff_fac hc (by omega : j-k≤d+d)).2]
  · have h1 := degree_polyOf d (rVal Z 0)
    have h2 := degree_polyOf d (qVal Z 0)
    have h3 := degree_polyOf d (fVal W)
    unfold facU facV flatModulus
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_mul_le.trans (Nat.add_le_add h1 h2)) (by omega)),
      coeff_eq_zero_of_natDegree_lt (by omega : (polyOf d (fVal W)).natDegree<j)]

theorem genuine_has_no_factor {n d : Nat} {W P Z : List Bool} (h : GeoCheck n d W P)
    (hi : Irreducible (flatModulus d W)) : ¬ FactorCheck n d W Z := by
  intro hc
  obtain ⟨h1,h2⟩ := factor_positive hc
  have hu := hi.isUnit_or_isUnit (factor_product h hc).symm
  exact hu.elim (not_isUnit_of_natDegree_pos _ h1) (not_isUnit_of_natDegree_pos _ h2)

#print axioms factor_formula_standard
#print axioms factor_positive
#print axioms coeff_fac
#print axioms factor_accum
#print axioms factor_product
#print axioms genuine_has_no_factor
end
end ATG.PaperIVLocal1079
