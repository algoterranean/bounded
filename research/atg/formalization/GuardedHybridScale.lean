import GuardedHybridLower
import OppositeModAsymptotic

/-! Resource scales are simultaneous integer powers. The host has
logarithmic scale t^L, guarded small-fan scale t^A, and hard input
list scale at least 2^(t^B), with A<B. The theorem is entirely uniform
in the actual trees, host fan K, small fan H, and input dimension n. -/
namespace ATG.GuardedHybridNetwork
open ATG.PolynomialApproxComposition ATG.BooleanFieldApprox
open ATG.BooleanTensorLower ATG.ResidueCharacterApprox
set_option maxHeartbeats 2000000
noncomputable section
variable (p : Nat) [Fact p.Prime]
variable {K H : Nat} {I : Type*}

theorem networkSize (N : Network p K H I) (D : Nat)
    (hd : depth p N≤D) : internalCount (lower (r:=1) p N)≤(K+H+2)^D := by
  induction N generalizing D with
  | const | input => simp [lower,internalCount]
  | neg g ih =>
    cases D with
    | zero => simp [depth] at hd
    | succ d =>
      have ht := ih d (Nat.le_of_succ_le_succ hd)
      simp only [lower,internalCount,Fin.sum_univ_one]
      rw [pow_succ]
      have hh : 1≤(K+H+2)^d := Nat.pow_pos (by omega)
      nlinarith
  | any f ih | all f ih | modp _ f ih =>
    cases D with
    | zero => simp [depth] at hd
    | succ d =>
      have he : ∀ i,depth p (f i)≤d := fun i=>
        (Finset.le_sup (f:=fun j=>depth p (f j)) (Finset.mem_univ i)).trans
          (Nat.le_of_succ_le_succ hd)
      have hs : (∑ i,internalCount (lower (r:=1) p (f i)))≤K*(K+H+2)^d := by
        calc
          _ ≤ ∑ _i:Fin K,(K+H+2)^d := Finset.sum_le_sum (fun i _=>ih _ _ (he i))
          _ = _ := by simp
      simp only [lower,internalCount]
      rw [pow_succ]
      have hh : 1≤(K+H+2)^d := Nat.pow_pos (by omega)
      nlinarith
  | table _ f ih =>
    cases D with
    | zero => simp [depth] at hd
    | succ d =>
      have he : ∀ i,depth p (f i)≤d := fun i=>
        (Finset.le_sup (f:=fun j=>depth p (f j)) (Finset.mem_univ i)).trans
          (Nat.le_of_succ_le_succ hd)
      have hs : (∑ i,internalCount (lower (r:=1) p (f i)))≤H*(K+H+2)^d := by
        calc
          _ ≤ ∑ _i:Fin H,(K+H+2)^d := Finset.sum_le_sum (fun i _=>ih _ _ (he i))
          _ = _ := by simp
      simp only [lower,ATG.GuardedPrefixTruthTable.smallGate,internalCount]
      rw [pow_succ]
      have hh : 1≤(K+H+2)^d := Nat.pow_pos (by omega)
      nlinarith

theorem eventual_hybrid_parameters (p q C A B L D : Nat) (hp : 2≤p)
    (hA : 1≤A) (hAB : A<B) :
    ∃ t₀, ∀ t≥t₀,∀ K H n,
      K+H+2≤2^(C*t^L) → H≤2^(C*t^A) → 2^(t^B)≤n →
      ∃ r d s : Nat,0<r ∧ (max H (r*(p-1)))^D≤d ∧ d+s+s<n ∧
        16*(n-2*s-1)^2≤n/2+1 ∧ 8*q*(K+H+2)^D<3*p^r := by
  let c := 8*q+1
  let Q := max C 1
  obtain ⟨t₁,ht₁⟩ := ATG.OppositeModNetwork.eventually_coeff_pow ((C*D+c)*(p-1)) L
  refine ⟨max (max t₁ 1) (2*Q*D+10),fun t ht K H n hK hH hn=>?_⟩
  have ht1 : 1≤t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htb : 2*Q*D+10≤t := (le_max_right _ _).trans ht
  let r:= C*D*t^L+c
  have hr : 0<r := by dsimp [r,c]; omega
  have htc : t₁≤t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have htL : 1≤t^L := Nat.pow_pos (by omega)
  have hrpoly : r*(p-1)≤((C*D+c)*(p-1))*t^L := by
    calc
      _ ≤ (C*D*t^L+c*t^L)*(p-1) := Nat.mul_le_mul_right _ (Nat.add_le_add_left
        (by simpa using Nat.mul_le_mul_left c htL) _)
      _ = _ := by ring
  have hrsmall : r*(p-1)≤2^(Q*t^A) := by
    have htA : t≤t^A := by
      simpa using (Nat.pow_le_pow_right (by omega : 0<t) hA)
    have hQ : 1≤Q := le_max_right _ _
    have hpow : t≤Q*t^A := htA.trans (by simpa using Nat.mul_le_mul_right (t^A) hQ)
    exact ((hrpoly.trans_lt (ht₁ t htc)).le).trans (Nat.pow_le_pow_right (by decide) hpow)
  have hH' : H≤2^(Q*t^A) := hH.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (le_max_left C 1)))
  let d := (max H (r*(p-1)))^D
  let s := (n-d-1)/2
  have hdbig : d≤2^(Q*D*t^A) := by
    dsimp [d]
    calc
      _≤(2^(Q*t^A))^D := Nat.pow_le_pow_left (max_le hH' hrsmall) _
      _ = _ := by rw [←pow_mul]; congr 1; ring
  have hdpos : 1≤d := Nat.pow_pos (by
    have hp1 : 0<p-1 := by omega
    exact lt_of_lt_of_le (Nat.mul_pos hr hp1) (le_max_right _ _))
  have hbound : 32*(d+2)^2<n := by
    have htA : 1≤t^A := Nat.pow_pos (by omega)
    have hB : t^(A+1)≤t^B := Nat.pow_le_pow_right (by omega) (by omega)
    have hexp : 9+2*(Q*D*t^A)<t^B := by rw [pow_succ] at hB; nlinarith
    calc
      _ ≤ (2^9:Nat)*d^2 := by nlinarith
      _ ≤ (2^9:Nat)*(2^(Q*D*t^A))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdbig _)
      _ = 2^(9+2*(Q*D*t^A)) := by rw [←pow_mul,←pow_add]; congr 1; omega
      _ < 2^(t^B) := Nat.pow_lt_pow_right (by decide) hexp
      _ ≤ n := hn
  have hdlt : d<n := by nlinarith
  have hss : 2*s≤n-d-1 ∧ n-d-1<2*s+2 := by dsimp [s]; omega
  have hgap : d+s+s<n := by omega
  have hw : 16*(n-2*s-1)^2≤n/2+1 := by
    have hh : 16*(n-2*s-1)^2≤16*(d+2)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    omega
  have hc : 8*q<2^c := by
    dsimp [c]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self (by decide : 1<2))
  have hbig : 8*q*(K+H+2)^D < p^r := by
    calc
      _≤8*q*(2^(C*t^L))^D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)
      _<2^c*(2^(C*t^L))^D := Nat.mul_lt_mul_of_pos_right hc (by positivity)
      _=2^r := by dsimp [r]; rw [←pow_mul,←pow_add]; congr 1; ring
      _≤p^r := Nat.pow_le_pow_left hp _
  exact ⟨r,d,s,hr,le_rfl,hgap,hw,hbig.trans_le (by omega)⟩

variable (q : Nat) [Fact q.Prime]

theorem eventual_guarded_mod_impossible (hpq : p≠q) (C A B L D : Nat)
    (hA : 1≤A) (hAB : A<B) :
    ∃ t₀, ∀ t≥t₀,∀ K H n,
      K+H+2≤2^(C*t^L) → H≤2^(C*t^A) → 2^(t^B)≤n →
      ∀ N : Network p K H (Fin n⊕Fin q),depth p N≤D →
      ¬ ∀ x : (Fin n⊕Fin q)→Bool,
        trueValue (bitVec x) (lower (r:=1) p N) =
          (if weight x%q=0 then 1 else 0) := by
  obtain ⟨t₀,h⟩ := eventual_hybrid_parameters p q C A B L D (Fact.out : p.Prime).two_le hA hAB
  refine ⟨t₀,fun t ht K H n hK hH hn N hD htarg=>?_⟩
  obtain ⟨r,d,s,hr,hd,hgap,hw,hs⟩:=h t ht K H n hK hH hn
  have hbase : 0<max H (r*(p-1)) := by
    have hp := (Fact.out : p.Prime).two_le
    exact (Nat.mul_pos hr (by omega)).trans_le (le_max_right _ _)
  have hdegree := (Nat.pow_le_pow_right hbase hD).trans hd
  have hsize : size p N≤(K+H+2)^D := networkSize p N D hD
  have hsmall := (Nat.mul_le_mul_left (8*q) hsize).trans_lt hs
  apply finite_mod_impossible p q hpq N r d s hr hdegree
    (by simpa using hgap) (by simpa using hw) hsmall
  intro x
  have he (a b : Nat) (M : Network p K H (Fin n⊕Fin q)) :
      trueValue (bitVec x) (lower (r:=a) p M)=
        trueValue (bitVec x) (lower (r:=b) p M) := by
    induction M with
    | const | input => rfl
    | neg M ih => simp [lower,trueValue,ih]
    | any f ih | all f ih | modp _ f ih =>
      simp [lower,trueValue,ih]
    | table _ f ih => simp [lower,ATG.GuardedPrefixTruthTable.smallGate,trueValue,ih]
  rw [he r 1 N,htarg]
#print axioms networkSize
#print axioms eventual_hybrid_parameters
#print axioms eventual_guarded_mod_impossible
end
end ATG.GuardedHybridNetwork
