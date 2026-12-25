import PaperIVPrimeConstruct1081
namespace ATG.PaperIVPrimeConstruct1081
open Polynomial ATG.PaperIVFieldCoordinate1080

def allPairs (p : ℕ) : List (Pair p) := (residues p).product (residues p)
theorem allPairs_length (p : ℕ) : (allPairs p).length=p*p := by
  unfold allPairs
  exact (List.length_product (residues p) (residues p)).trans (by rw [residues_length])
theorem mem_allPairs (p : ℕ) [NeZero p] (x : Pair p) : x∈allPairs p := by
  rcases x with ⟨a,b⟩
  exact List.mem_product.mpr ⟨mem_residues p a,mem_residues p b⟩

def twoExponent (p : ℕ) : ℕ := (p^2-1).factorization 2
def orderTest {p : ℕ} (b : ZMod p) (c : ℕ) (x : Pair p) : Bool :=
  decide (pairPow b x (2^c)=pairOne p ∧ pairPow b x (2^(c-1))≠pairOne p)
def choosePair {p : ℕ} (b : ZMod p) : Option (Pair p) :=
  (allPairs p).find? (orderTest b (twoExponent p))

theorem exponent_properties (p : ℕ) (hp : p.Prime) (hp2 : p≠2) :
    4 ∣ (p^2:ℤ)-1 ∧ ¬(2:ℤ)∣(p^2:ℤ) ∧
    emultiplicity (2:ℤ) ((p^2:ℤ)-1)=(twoExponent p:ENat) ∧
    0<twoExponent p ∧ 2^twoExponent p≤p^2-1 := by
  let q := p^2
  have hq : 1<q := by dsimp [q]; nlinarith [hp.one_lt]
  have hodd : p%2=1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two hp2; omega
  have h4 : q%4=1 := by
    dsimp [q]
    rw [show p = 2*(p/2)+1 by omega]
    rw [show (2*(p/2)+1)^2 = 4*((p/2)^2+(p/2))+1 by ring]
    simp
  have hd4 : 4 ∣ (q:ℤ)-1 := by omega
  have hn2 : ¬(2:ℤ)∣(q:ℤ) := by omega
  have hf : FiniteMultiplicity (2:ℕ) (q-1) :=
    Nat.finiteMultiplicity_iff.mpr ⟨by decide,by omega⟩
  have hc : emultiplicity (2:ℕ) (q-1) = (twoExponent p:ENat) := by
    rw [hf.emultiplicity_eq_multiplicity,Nat.multiplicity_eq_factorization (by decide) (by omega)]
    rfl
  have hcI : emultiplicity (2:ℤ) ((q:ℤ)-1)=(twoExponent p:ENat) := by
    have ht : ((q-1:ℕ):ℤ)=(q:ℤ)-1 := by omega
    rw [← ht]
    calc
      _ = emultiplicity (2:ℕ) (q-1) := Int.natCast_emultiplicity 2 (q-1)
      _ = _ := hc
  have hd : (2:ℕ)^twoExponent p ∣ q-1 := pow_dvd_iff_le_emultiplicity.mpr (by rw [hc])
  have hpos : 0<twoExponent p := by
    have h2 : 2∣q-1 := by omega
    have h := pow_dvd_iff_le_emultiplicity.mp (show (2:ℕ)^1∣q-1 by simpa using h2)
    rw [hc] at h
    exact_mod_cast h
  have h4' : 4 ∣ (p^2:ℤ)-1 := by exact_mod_cast hd4
  have hn2' : ¬(2:ℤ)∣(p^2:ℤ) := by exact_mod_cast hn2
  have hc' : emultiplicity (2:ℤ) ((p^2:ℤ)-1)=(twoExponent p:ENat) := by exact_mod_cast hcI
  exact ⟨h4',hn2',hc',hpos,Nat.le_of_dvd (by omega) hd⟩

noncomputable section
variable {p : ℕ} [Fact p.Prime]
theorem orderTest_exact (b : ZMod p) (hb : Irreducible (X^2-C b : (ZMod p)[X]))
    (c : ℕ) (hc : 0<c) (x : Pair p) :
    orderTest b c x=true ↔ orderOf (pairEval b x)=2^c := by
  letI : Fact (Irreducible (X^2-C b : (ZMod p)[X])) := ⟨hb⟩
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have he (n : ℕ) : pairPow b x n=pairOne p ↔ pairEval b x^n=1 := by
    constructor
    · intro h
      rw [← pairEval_pow,h,pairEval_one]
    · intro h
      apply pairEval_injective b
      rw [pairEval_pow,pairEval_one,h]
  simp only [orderTest,decide_eq_true_eq]
  constructor
  · rintro ⟨h1,h2⟩
    have hh1 := (he _).mp h1
    have hh2 : ¬ pairEval b x ^ 2^(c-1)=1 := fun h => h2 ((he _).mpr h)
    have h3 : pairEval b x ^ 2^((c-1)+1)=1 := by simpa [Nat.sub_add_cancel hc] using hh1
    have h := orderOf_eq_prime_pow hh2 h3
    rwa [Nat.sub_add_cancel hc] at h
  · intro h
    refine ⟨(he _).mpr ?_,?_⟩
    · rw [← h,pow_orderOf_eq_one]
    · intro hf
      have hd := orderOf_dvd_of_pow_eq_one ((he _).mp hf)
      rw [h] at hd
      exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide) (by omega : c-1<c))) (Nat.le_of_dvd (by positivity) hd)

/-- A finite executable search among p² base-field pairs with polynomial
numerical bounds on all tested exponents chooses a genuine primitive
two-primary coefficient, independently of the CNF. -/
theorem choosePair_correct (b : ZMod p) (hb : Irreducible (X^2-C b : (ZMod p)[X]))
    (hp2 : p≠2) :
    ∃ x, choosePair b=some x ∧ ∀ n, Irreducible (powerBinomial (pairEval b x) n) := by
  classical
  let hp : p.Prime := Fact.out
  let f : (ZMod p)[X] := X^2-C b
  letI : Fact (Irreducible f) := ⟨hb⟩
  let pb := AdjoinRoot.powerBasis (f:=f) hb.ne_zero
  letI : Fintype (AdjoinRoot f) := Fintype.ofEquiv _ pb.basis.equivFun.toEquiv.symm
  let c := twoExponent p
  have H := exponent_properties p hp hp2
  have hcard : Fintype.card (AdjoinRoot f)=p^2 := by
    rw [Module.card_fintype pb.basis,ZMod.card,Fintype.card_fin]
    change p^f.natDegree=p^2
    rw [show f.natDegree=2 from natDegree_X_pow_sub_C]
  have hq : 1 < p^2 := by nlinarith [hp.one_lt]
  have hd : (2:ℕ)^c ∣ p^2-1 := by
    apply (Nat.Prime.pow_dvd_iff_le_factorization (by decide) (by omega : p^2-1≠0)).mpr
    exact le_rfl
  have hdu : (2:ℕ)^c ∣ Fintype.card (AdjoinRoot f)ˣ := by
    rw [Fintype.card_units,hcard]; exact hd
  have hcount := IsCyclic.card_orderOf_eq_totient (α:=(AdjoinRoot f)ˣ) hdu
  have hpos : 0 < Nat.totient (2^c) := Nat.totient_pos.mpr (by positivity)
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (hcount ▸ hpos)
  have huo : orderOf (u:AdjoinRoot f)=2^c := orderOf_units.trans (Finset.mem_filter.mp hu).2
  obtain ⟨x,hx⟩ := pairEval_surjective b (u:AdjoinRoot f)
  have ht : orderTest b c x=true := (orderTest_exact b hb c H.2.2.2.1 x).mpr (by rw [hx]; exact huo)
  have hs : (choosePair b).isSome := List.find?_isSome.mpr ⟨x,mem_allPairs p x,ht⟩
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp hs
  have hty : orderTest b c y=true := (List.find?_eq_some_iff_append.mp hy).1
  have horder := (orderTest_exact b hb c H.2.2.2.1 y).mp hty
  refine ⟨y,hy,fun n=>?_⟩
  exact binomial_irreducible (p^2) c n hcard hq H.1 H.2.1 H.2.2.1 H.2.2.2.1 _ horder

end

#print axioms allPairs_length
#print axioms mem_allPairs
#print axioms exponent_properties
#print axioms orderTest_exact
#print axioms choosePair_correct
end ATG.PaperIVPrimeConstruct1081
