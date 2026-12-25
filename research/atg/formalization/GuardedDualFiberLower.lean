import GuardedDualFiber

/-! Uniform failure bound for each actual program, all fixed other
blocks. This is finite nonuniform circuit lower bound, not an assumed
independence of the two candidate outputs. -/
namespace ATG.GuardedDualPrograms
open ATG.GuardedOrbitCover ATG.GuardedGateCompiler ATG.CoordinateResourcePrograms
open ATG.GuardedGateNetwork ATG.GuardedRationalScales
open scoped BigOperators
noncomputable section
local instance propDec (p : Prop) : Decidable p := Classical.propDecidable p

theorem uniform_fiber_sparse (G : DualParams) (side flip : Bool)
    [Fact (char G flip).Prime] [Fact (targetPrime G side).Prime]
    (hdist : char G flip≠targetPrime G side)
    (hp : 0<G.p) (hq : 0<G.q) (hm : 0<targetPrime G side)
    (w : DProgram) (J C A B L : Nat) (hJ : 0<J)
    (hA : 1≤A) (hAB : A<B) (hAL : A≤L)
    (hsmall : ∀ t,1≤t→smallCap G flip (2^(t^L))≤2^(C*t^A)) :
    ∃ t₀,∀ t≥t₀,∀ N : Nat,
      2^(t^B)+(targetPrime G side)≤N →
      N≤2^(t^L)+2 →
      N*(targetPrime G side-1)=targetLen G side (2^(t^L)) →
      G.leftN (2^(t^L))+G.rightN (2^(t^L))≤2^(t^L)+2 →
      ∀ fixed : List Bool,fixed.length=otherLen G side (2^(t^L)) →
        J*((Finset.univ : Finset (Fin N→ZMod (targetPrime G side))).filter
          (fun y=>fiberSuccess G side (2^(t^L)) fixed (groupBits y) w)).card <
          Fintype.card (Fin N→ZMod (targetPrime G side)) := by
  classical
  let q := targetPrime G side
  let p := char G flip
  let F := checkedTargetFamily G flip side q hp hq hm w
  let M (n : Nat) := F.fan n + J*((n+2)*q+1)+1
  have hM : Growth M := growth_add
    (growth_add F.growth (growth_mul (growth_const J)
      (growth_add (growth_mul growth_base (growth_const q)) (growth_const 1)))) (growth_const 1)
  obtain ⟨e,he⟩:=hM
  let C' := 2*e+C+3
  obtain ⟨t₀,hN⟩:=eventual_guarded_gate_impossible_fin p q hdist C' A B L (F.D+2) hA hAB
  refine ⟨max t₀ 1,fun t ht N hNlow hNhigh hR hcap fixed hf=>?_⟩
  let n := 2^(t^L)
  let H := smallCap G flip n
  let S : Finset (Fin N→ZMod q) := Finset.univ.filter
    (fun y=>fiberSuccess G side n fixed (groupBits y) w)
  by_contra! hdensity
  obtain ⟨g,hgD,hgK,hgH,hg⟩:=dense_checked_gate p q N J F.D (F.fan n) H hJ side fixed S
    (fun a=>F.gate n a.val) (fun a=>F.depth_ok n _) (fun a=>F.fan_ok n _)
    (fun a=>F.small_ok n _)
    (fun y a=>by simpa [S,F] using actual_menu_hyp G side flip hp hq hm n N fixed w hf hR hcap y a)
    hdensity
  have hK : max (J*(N*q+1)) (max (F.fan n) 1)≤M n := by
    have h1 : J*(N*q+1)≤J*((n+2)*q+1) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ hNhigh) _)
    dsimp [M]
    omega
  have ht1 : 1≤t := (le_max_right ..).trans ht
  have hh : H≤2^(C*t^A) := hsmall t ht1
  have hb : M n+H+2≤2^(C'*t^L) :=
    polynomial_host_bound ht1 hAL (he n) hh
  have hh' : H≤2^(C'*t^A) := hh.trans (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_right _ (by dsimp [C'];omega)))
  have hqN : q≤N := (Nat.le_add_left q (2^(t^B))).trans hNlow
  let N' := N-q
  have heN : N'+q=N := Nat.sub_add_cancel hqN
  have hlo : 2^(t^B)≤N' := Nat.le_sub_of_add_le hNlow
  -- Transport the genuine finite input dimension, without changing the gate.
  have hg' : ∀ x : Fin (N'+q)→Bool,holds p (varSlots x) g↔ATG.ResidueCharacterApprox.weight x%q=0 := by
    rw [heN]
    exact hg
  let R : Nat→Nat→Option (Fin (N'+q)) := fun j i=>if j=0 then
    if h:i<N'+q then some ⟨i,h⟩ else none else none
  apply hN t ((le_max_left ..).trans ht) (M n) H N' hb hh' hlo g R hgD
    (fan_mono hK _ hgK) hgH
  intro x
  rw [←varSlots_encoding]
  exact hg' x

#print axioms uniform_fiber_sparse
end
end ATG.GuardedDualPrograms
