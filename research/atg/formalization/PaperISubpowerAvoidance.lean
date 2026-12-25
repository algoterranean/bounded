import GuardedAdviceAvoidance

/-! Subpower small gates measured against the actual polynomially related
host and hard input dimensions. No fixed stretched-power exponent is imposed. -/
set_option maxHeartbeats 2000000
namespace PaperI.SubpowerAvoidance
open ATG.GuardedHybridNetwork ATG.GuardedGateNetwork ATG.GuardedGateCompiler
open ATG.GuardedResourcePrograms ATG.GuardedAdviceEncoding ATG.GuardedAdvicePrograms
open ATG.GuardedAdviceEnumerate ATG.GuardedAdviceAvoidance
open ATG.GuardedRationalScales ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.PolynomialApproxComposition ATG.BooleanFieldApprox ATG.BooleanTensorLower
open ATG.ResidueCharacterApprox ATG.CoordinateResourcePrograms
open ATGPaperIIIModSyntax
noncomputable section

def SubpowerCap (H : Nat→Nat) : Prop :=
  ∀ d : Nat, ∃ t₀, ∀ t≥t₀, H (2^(2*t))^d≤2^(t/4)

theorem subpower_parameters (p q C D : Nat) (hp : 2≤p) :
    ∃ t₀, ∀ t≥t₀,∀ K H n,
      K+H+2≤2^(C*(2*t)) → H^D≤2^(t/4) → 2^t≤n →
      ∃ r d s : Nat,0<r ∧ (max H (r*(p-1)))^D≤d ∧ d+s+s<n ∧
        16*(n-2*s-1)^2≤n/2+1 ∧ 8*q*(K+H+2)^D<3*p^r := by
  let c := 8*q+1
  let J := (16*C*D+c)*(p-1)
  obtain ⟨t₁,ht₁⟩ := ATG.OppositeModNetwork.eventually_coeff_pow (J^D) D
  refine ⟨4*t₁+40,fun t ht K H n hK hH hn=>?_⟩
  let k:=t/4
  have hk1 : 1≤k := by dsimp [k];omega
  have htk : t≤8*k := by dsimp [k];omega
  have hkt₁ : t₁≤k := by dsimp [k];omega
  let r:=C*D*(2*t)+c
  have hr : 0<r := by dsimp [r,c];omega
  have hrpoly : r*(p-1)≤J*k := by
    dsimp [r,J]
    have hh : 2*t≤16*k := by omega
    have h1 := Nat.mul_le_mul_left (C*D) hh
    have h2 : c≤c*k := by simpa using Nat.mul_le_mul_left c hk1
    have h : C*D*(2*t)+c≤(16*C*D+c)*k := by
      calc
        _≤C*D*(16*k)+c*k := Nat.add_le_add h1 h2
        _=_ := by ring
    exact Nat.mul_le_mul_right _ h |>.trans_eq (by ring)
  have hrpow : (r*(p-1))^D≤2^k := by
    calc
      _≤(J*k)^D := Nat.pow_le_pow_left hrpoly _
      _=J^D*k^D := mul_pow _ _ _
      _≤2^k := (ht₁ k hkt₁).le
  let d := (max H (r*(p-1)))^D
  let s := (n-d-1)/2
  have hdbig : d≤2^k := by
    dsimp [d]
    rcases le_total H (r*(p-1)) with h|h
    · rw [max_eq_right h];exact hrpow
    · rw [max_eq_left h];exact hH
  have hdpos : 1≤d := Nat.pow_pos (by
    have hp1 : 0<p-1 := by omega
    exact lt_of_lt_of_le (Nat.mul_pos hr hp1) (le_max_right _ _))
  have hbound : 32*(d+2)^2<n := by
    have hexp : 9+2*k<t := by dsimp [k];omega
    calc
      _ ≤ (2^9:Nat)*d^2 := by nlinarith
      _ ≤ (2^9:Nat)*(2^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdbig _)
      _ = 2^(9+2*k) := by rw [←pow_mul,←pow_add]; congr 1; omega
      _ < 2^t := Nat.pow_lt_pow_right (by decide) hexp
      _ ≤ n := hn
  have hdlt : d<n := by nlinarith
  have hss : 2*s≤n-d-1 ∧ n-d-1<2*s+2 := by dsimp [s]; omega
  have hgap : d+s+s<n := by omega
  have hw : 16*(n-2*s-1)^2≤n/2+1 := by
    have hh : 16*(n-2*s-1)^2≤16*(d+2)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    omega
  have hc : 8*q<2^c := by
    dsimp [c]
    exact (Nat.lt_succ_self _).trans (Nat.lt_pow_self (by decide : 1<2))
  have hbig : 8*q*(K+H+2)^D < p^r := by
    calc
      _≤8*q*(2^(C*(2*t)))^D := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)
      _<2^c*(2^(C*(2*t)))^D := Nat.mul_lt_mul_of_pos_right hc (by positivity)
      _=2^r := by dsimp [r]; rw [←pow_mul,←pow_add]; congr 1; ring
      _≤p^r := Nat.pow_le_pow_left hp _
  exact ⟨r,d,s,hr,le_rfl,hgap,hw,hbig.trans_le (by omega)⟩

variable (p q : Nat) [Fact p.Prime] [Fact q.Prime]

theorem eventual_subpower_mod_impossible (hpq : p≠q) (C D : Nat) :
    ∃ t₀, ∀ t≥t₀,∀ K H n,
      K+H+2≤2^(C*(2*t)) → H^D≤2^(t/4) → 2^t≤n →
      ∀ N : Network p K H (Fin n⊕Fin q),depth p N≤D →
      ¬ ∀ x : (Fin n⊕Fin q)→Bool,
        trueValue (bitVec x) (lower (r:=1) p N) =
          (if weight x%q=0 then 1 else 0) := by
  obtain ⟨t₀,h⟩ := subpower_parameters p q C D (Fact.out : p.Prime).two_le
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
    | neg M ih => simp [ATG.GuardedHybridNetwork.lower,trueValue,ih]
    | any f ih | all f ih | modp _ f ih =>
      simp [ATG.GuardedHybridNetwork.lower,trueValue,ih]
    | table _ f ih => simp [ATG.GuardedHybridNetwork.lower,ATG.GuardedPrefixTruthTable.smallGate,trueValue,ih]
  rw [he r 1 N,htarg]
theorem eventual_subpower_gate_impossible (hpq : p≠q) (C D : Nat) :
    ∃ t₀, ∀ t≥t₀,∀ K H n,
      K+H+2≤2^(C*(2*t)) → H^D≤2^(t/4) → 2^t≤n →
      ∀ (g : MG) (R : Nat→Nat→Option (Fin n⊕Fin q)),
        depthBound D g → fanBound K g → smallBound H g →
        ¬ ∀ x : (Fin n⊕Fin q)→Bool,
          holds p (fun j i=>∃ a,R j i=some a ∧ x a=true) g ↔ weight x%q=0 := by
  obtain ⟨t₀,h⟩:=eventual_subpower_mod_impossible p q hpq C D
  refine ⟨t₀,fun t ht K H n hK hH hn g R hD hF hSmall htarg=>?_⟩
  apply h t ht K H n hK hH hn (toNetwork p K H R g) (depth_toNetwork p K H R g D hD)
  intro x
  rw [toNetwork_value p K H 1 R x _ (fun _ _=>Iff.rfl) g hF hSmall]
  simp only [enc,htarg]

/-- Same theorem with actual indexed raw input length n+q. -/
theorem eventual_subpower_gate_impossible_fin (hpq : p≠q) (C D : Nat) :
    ∃ t₀, ∀ t≥t₀,∀ K H n,
      K+H+2≤2^(C*(2*t)) → H^D≤2^(t/4) → 2^t≤n →
      ∀ (g : MG) (R : Nat→Nat→Option (Fin (n+q))),
        depthBound D g → fanBound K g → smallBound H g →
        ¬ ∀ x : Fin (n+q)→Bool,
          holds p (fun j i=>∃ a,R j i=some a ∧ x a=true) g ↔ weight x%q=0 := by
  obtain ⟨t₀,h⟩:=eventual_subpower_gate_impossible p q hpq C D
  refine ⟨t₀,fun t ht K H n hK hH hn g R hD hF hS htarg=>?_⟩
  let e : Fin n⊕Fin q ≃ Fin (n+q) := finSumFinEquiv
  let R' : Nat→Nat→Option (Fin n⊕Fin q) := fun j i=>(R j i).map e.symm
  apply h t ht K H n hK hH hn g R' hD hF hS
  intro x
  have hslot : (fun j i=>∃ a,R' j i=some a ∧ x a=true) =
      (fun j i=>∃ a,R j i=some a ∧ (x∘e.symm) a=true) := by
    funext j i
    apply propext
    simp only [R',Option.map_eq_some_iff,Function.comp_apply]
    constructor
    · rintro ⟨a,⟨b,hb,rfl⟩,hx⟩; exact ⟨b,hb,hx⟩
    · rintro ⟨b,hb,hx⟩; exact ⟨e.symm b,⟨b,hb,rfl⟩,hx⟩
  rw [hslot,htarg,ATG.MixedGateNetwork.weight_equiv e.symm x]


omit [Fact p.Prime] [Fact q.Prime] in
theorem subpower_pack_fit (q k t : Nat) (ht : 26*k+q+5≤t) :
    packSize (2^t+q) k≤2^(2*t)+2 := by
  let c:=26*k+3
  have hq : q+1≤2^t := by
    have hq' : q+1≤t := by omega
    exact hq'.trans (Nat.lt_pow_self (by decide : 1<2)).le
  have hc : c≤2^c := (Nat.lt_pow_self (by decide : 1<2)).le
  have hce : c+(t+1)≤2*t := by dsimp [c];omega
  calc
    _≤c*(2^t+q+1) := packSize_linear _ _
    _≤2^c*(2^(t+1)) := Nat.mul_le_mul hc (by rw [pow_succ]; omega)
    _=2^(c+(t+1)) := (pow_add 2 c (t+1)).symm
    _≤2^(2*t)+2 := (Nat.pow_le_pow_right (by decide : 0<2) hce).trans (by omega)

def subpowerTarget (q n : Nat) : Nat := min (2^(Nat.log 2 n/2)+q) (n+2)

theorem subpowerTarget_bound (q n : Nat) : subpowerTarget q n≤n+2 := min_le_right _ _

theorem subpowerTarget_at {q t : Nat} (ht : 2^t+q≤2^(2*t)+2) :
    subpowerTarget q (2^(2*t))=2^t+q := by
  unfold subpowerTarget
  rw [Nat.log_pow (by decide : 1<2),show 2*t/2=t by omega,min_eq_left ht]

theorem impossible_subpower_family (hpq : p≠q)
    (H : Nat→Nat) (hH : SubpowerCap H)
    {P : Nat→List Bool→Unit→Prop} (F : Family p H P) :
    ∃ t₀,∀ t≥t₀,
      ¬ ∀ X : List Bool, X.length=2^t+q →
        (P (2^(2*t)) X () ↔ weight (ATGPaperIIIModSyntax.inputBits X (2^t+q))%q=0) := by
  obtain ⟨e,he⟩ := F.growth
  let C' := 2*e+4
  obtain ⟨t₀,hN⟩:=eventual_subpower_gate_impossible_fin p q hpq C' F.D
  obtain ⟨t₁,h₁⟩:=hH 1
  obtain ⟨t₂,h₂⟩:=hH F.D
  refine ⟨max (max t₀ t₁) (max t₂ (q+31)),fun t ht htrue=>?_⟩
  have ht0 : t₀≤t := by omega
  have ht1 : t₁≤t := by omega
  have ht2 : t₂≤t := by omega
  have hqt : q+31≤t := by omega
  let n := 2^(2*t)
  let r := 2^t
  have hlen : r+q≤n+2 := by
    have h := subpower_pack_fit q 1 t (by omega)
    unfold packSize start at h
    omega
  let R : Nat→Nat→Option (Fin (r+q)) := fun j i=>if j=0 then
    if hi:i<r+q then some ⟨i,hi⟩ else none else none
  have hFan : F.fan n≤(2^(2*t)+2)^e := he n
  have hSmall : H n≤2^(2*t) := by
    have h:=h₁ t ht1
    rw [pow_one] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hbound : F.fan n+H n+2≤2^(C'*(2*t)) := by
    have h := polynomial_host_bound (C:=1) (A:=1) (L:=1) (t:=2*t)
      (by omega) (by omega) (by simpa using hFan) (by simpa using hSmall)
    simpa [C'] using h
  have hSmall' : H n^F.D≤2^(t/4) := h₂ t ht2
  apply hN t ht0 (F.fan n) (H n) r hbound hSmall' le_rfl
    (F.gate n ()) R (F.depth_ok n ()) (F.fan_ok n ()) (F.small_ok n ())
  intro x
  let X := List.ofFn x
  have hX : X.length=r+q := by simp [X]
  have hslot : (fun j i=>∃ a,R j i=some a ∧ x a=true) = ATG.GuardedGateCompiler.inputBits X := by
    funext j i
    apply propext
    unfold ATG.GuardedGateCompiler.inputBits R
    by_cases hj:j=0
    · simp only [hj,if_true,true_and]
      by_cases hi:i<r+q
      · simp only [dif_pos hi,Option.some.injEq,exists_eq_left']
        exact (show ATGPaperIIIModSyntax.inputBits X (r+q) ⟨i,hi⟩ = true ↔ x ⟨i,hi⟩=true from by
          rw [ATG.MixedPortfolioLower.ofFn_bits]).symm
      · constructor
        · simp [hi]
        · intro h; exact (hi (by have := rawBit_lt h; simpa [X] using this)).elim
    · simp [hj]
  rw [hslot,F.correct n X (hX ▸ hlen) ()]
  change P n X () ↔ weight x%q=0
  have hinput : ATGPaperIIIModSyntax.inputBits X (r+q)=x :=
    funext (ATG.MixedPortfolioLower.ofFn_bits x)
  exact (htrue X hX).trans (by rw [hinput])


theorem actual_uniform_subpower_advice_avoidance (hpq : p≠q)
    (H : Nat→Nat) (hH : SubpowerCap H)
    {k : Nat} (codes : Fin k→AProgram) :
    ∃ t₀,∀ t≥t₀,∃ X : List Bool,X.length=2^t+q ∧
      ∀ i : Fin k,∀ a : Nat→Nat,(∀ j,a j≤T (2^t+q))→
        ¬ModLocal q (2^t+q) (trim X) (getS (runA p H (2^(2*t)) X a (codes i))) := by
  classical
  have hp := (Fact.out : p.Prime).pos
  have hq := (Fact.out : q.Prime).pos
  let K := Finset.univ.sup (fun i : Fin k=>support (codes i))
  have hK : ∀ i : Fin k,support (codes i)≤K :=
    fun i=>Finset.le_sup (f:=fun i=>support (codes i)) (Finset.mem_univ i)
  let r := subpowerTarget q
  let F := familyUnion (fun i : Fin k=>
    checkedAdviceFamily p q H r hp (codes i) K (subpowerTarget_bound q))
  obtain ⟨t₀,hN⟩ := impossible_subpower_family p q hpq H hH F
  refine ⟨max t₀ (26*K+q+5),fun t ht=>?_⟩
  have ht0 : t₀≤t := by omega
  have htk : 26*K+q+5≤t := by omega
  have hpack := subpower_pack_fit q K t htk
  have hlen : 2^t+q≤2^(2*t)+2 := by unfold packSize start at hpack;omega
  have hr : r (2^(2*t))=2^t+q := subpowerTarget_at hlen
  by_contra! h
  apply hN t ht0
  intro X hx
  -- The underlying finite union is over fixed terms, the inner OR is
  -- over the actual (T+1)^K bounded numeric assignments.
  have hEq (i : Fin k) := ((checkedAdviceFamily p q H r hp (codes i) K
    (subpowerTarget_bound q)).correct (2^(2*t)) X (hx ▸ hlen) ()).symm.trans
      (checkedAdviceFamily_exact p q H r hp hq (codes i) K (hK i)
        (subpowerTarget_bound q) (2^(2*t)) X (hx.trans hr.symm) (hr.symm ▸ hpack))
  simp only [hr]
  simp only [hr] at hEq
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨a,_,hlocal,hbit⟩ := (hEq i).mp hi
    exact (ATG.MixedPortfolioLower.actual_final_bit q (2^t+q) hq X _ hlocal).mp hbit
  · intro hz
    obtain ⟨i,a,ha,hv⟩ := h X hx
    exact ⟨i,(hEq i).mpr ⟨a,fun j _=>ha j,hv,
      (ATG.MixedPortfolioLower.actual_final_bit q (2^t+q) hq X _ hv).mpr hz⟩⟩


#print axioms subpower_parameters
#print axioms eventual_subpower_mod_impossible
#print axioms eventual_subpower_gate_impossible
#print axioms eventual_subpower_gate_impossible_fin
#print axioms subpower_pack_fit
#print axioms subpowerTarget_bound
#print axioms subpowerTarget_at
#print axioms impossible_subpower_family
#print axioms actual_uniform_subpower_advice_avoidance
end
end PaperI.SubpowerAvoidance
