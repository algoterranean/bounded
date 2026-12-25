import GuardedDualFiniteAvoid

/-! Actual joint finite seed, from separate quantitative numerical
cap inequalities but one shared carrier and one shared program list.
The common model parameter is not two unrelated countermodels. -/
namespace ATG.GuardedDualPrograms
open ATG.GuardedOrbitCover ATG.GuardedGateCompiler ATG.CoordinateResourcePrograms
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section
local instance propDecSeed (p : Prop) : Decidable p := Classical.propDecidable p

theorem eventual_joint_avoidance (G : DualParams)
    [Fact G.p.Prime] [Fact G.q.Prime] (hdist:G.p≠G.q)
    (C₁ A₁ B₁ C₂ A₂ B₂ L : Nat) (hA₁:1≤A₁) (hA₂:1≤A₂)
    (hAB₁:A₁<B₁) (hAB₂:A₂<B₂) (hAL₁:A₁≤L) (hAL₂:A₂≤L)
    (hcap₁ : ∀ t,1≤t→smallCap G true (2^(t^L))≤2^(C₁*t^A₁))
    (hcap₂ : ∀ t,1≤t→smallCap G false (2^(t^L))≤2^(C₂*t^A₂))
    (N₁ N₂ : Nat→Nat)
    (hsize : ∀ᶠ t in (U:Filter Nat),
      2^(t^B₁)+G.p≤N₁ t ∧ 2^(t^B₂)+G.q≤N₂ t ∧
      N₁ t≤2^(t^L)+2 ∧ N₂ t≤2^(t^L)+2 ∧
      N₁ t*(G.p-1)=G.leftN (2^(t^L)) ∧
      N₂ t*(G.q-1)=G.rightN (2^(t^L)) ∧
      G.leftN (2^(t^L))+G.rightN (2^(t^L))≤2^(t^L)+2) :
    FiniteJointAvoidance G (fun t=>2^(t^L)) := by
  classical
  have hp := (Fact.out : G.p.Prime).pos
  have hq := (Fact.out : G.q.Prime).pos
  letI : Fact (char G true).Prime := ‹Fact G.q.Prime›
  letI : Fact (char G false).Prime := ‹Fact G.p.Prime›
  letI : Fact (targetPrime G false).Prime := ‹Fact G.p.Prime›
  letI : Fact (targetPrime G true).Prime := ‹Fact G.q.Prime›
  intro k
  have hJ : 0<3*k+1 := by omega
  have hL (j:Fin k) := uniform_fiber_sparse G false true hdist.symm hp hq hp
    (programAt j.val) (3*k+1) C₁ A₁ B₁ L hJ hA₁ hAB₁ hAL₁ hcap₁
  have hR (j:Fin k) := uniform_fiber_sparse G true false hdist hp hq hq
    (programAt j.val) (3*k+1) C₂ A₂ B₂ L hJ hA₂ hAB₂ hAL₂ hcap₂
  choose l hl using hL
  choose r hr using hR
  let T := (Finset.univ.sup l)+(Finset.univ.sup r)+1
  have hlev (j : Fin k) : l j≤T :=
    (Finset.le_sup (f:=l) (Finset.mem_univ j)).trans (by dsimp [T];omega)
  have hrev (j : Fin k) : r j≤T :=
    (Finset.le_sup (f:=r) (Finset.mem_univ j)).trans (by dsimp [T];omega)
  filter_upwards [hsize,eventually_above T] with t hs ht
  obtain ⟨hN₁,hN₂,hb₁,hb₂,hR₁,hR₂,hall⟩:=hs
  apply pointwise_pair_avoid G (2^(t^L)) (N₁ t) (N₂ t) k hR₁ hR₂ hall
  · intro j y
    have hh := hl j t ((hlev j).trans (by omega)) (N₁ t) hN₁ hb₁ hR₁ hall
      (groupBits y) (by rw [groupBits_length,hR₂]; rfl)
    exact (Nat.mul_le_mul_right _ (by omega : 3*k≤3*k+1)).trans (Nat.le_of_lt hh)
  · intro j x
    have hh := hr j t ((hrev j).trans (by omega)) (N₂ t) hN₂ hb₂ hR₂ hall
      (groupBits x) (by rw [groupBits_length,hR₁]; rfl)
    exact (Nat.mul_le_mul_right _ (by omega : 3*k≤3*k+1)).trans (Nat.le_of_lt hh)

theorem eventual_joint_avoidance_succ (G : DualParams)
    [Fact G.p.Prime] [Fact G.q.Prime] (hdist:G.p≠G.q)
    (C₁ A₁ B₁ C₂ A₂ B₂ L : Nat) (hA₁:1≤A₁) (hA₂:1≤A₂)
    (hAB₁:A₁<B₁) (hAB₂:A₂<B₂) (hAL₁:A₁≤L) (hAL₂:A₂≤L)
    (hcap₁ : ∀ t,1≤t→smallCap G true (2^(t^L))≤2^(C₁*t^A₁))
    (hcap₂ : ∀ t,1≤t→smallCap G false (2^(t^L))≤2^(C₂*t^A₂))
    (N₁ N₂ : Nat→Nat)
    (hsize : ∀ᶠ i in (U:Filter Nat),
      2^((i+1)^B₁)+G.p≤N₁ i ∧ 2^((i+1)^B₂)+G.q≤N₂ i ∧
      N₁ i≤2^((i+1)^L)+2 ∧ N₂ i≤2^((i+1)^L)+2 ∧
      N₁ i*(G.p-1)=G.leftN (2^((i+1)^L)) ∧
      N₂ i*(G.q-1)=G.rightN (2^((i+1)^L)) ∧
      G.leftN (2^((i+1)^L))+G.rightN (2^((i+1)^L))≤2^((i+1)^L)+2) :
    FiniteJointAvoidance G (fun i=>2^((i+1)^L)) := by
  classical
  have hp := (Fact.out : G.p.Prime).pos
  have hq := (Fact.out : G.q.Prime).pos
  letI : Fact (char G true).Prime := ‹Fact G.q.Prime›
  letI : Fact (char G false).Prime := ‹Fact G.p.Prime›
  letI : Fact (targetPrime G false).Prime := ‹Fact G.p.Prime›
  letI : Fact (targetPrime G true).Prime := ‹Fact G.q.Prime›
  intro k
  have hJ : 0<3*k+1 := by omega
  have hL (j:Fin k) := uniform_fiber_sparse G false true hdist.symm hp hq hp
    (programAt j.val) (3*k+1) C₁ A₁ B₁ L hJ hA₁ hAB₁ hAL₁ hcap₁
  have hR (j:Fin k) := uniform_fiber_sparse G true false hdist hp hq hq
    (programAt j.val) (3*k+1) C₂ A₂ B₂ L hJ hA₂ hAB₂ hAL₂ hcap₂
  choose l hl using hL
  choose r hr using hR
  let T := (Finset.univ.sup l)+(Finset.univ.sup r)+1
  have hlev (j : Fin k) : l j≤T :=
    (Finset.le_sup (f:=l) (Finset.mem_univ j)).trans (by dsimp [T];omega)
  have hrev (j : Fin k) : r j≤T :=
    (Finset.le_sup (f:=r) (Finset.mem_univ j)).trans (by dsimp [T];omega)
  filter_upwards [hsize,eventually_above T] with i hs ht
  let t := i+1
  have ht' : T≤t := by dsimp [t];omega
  obtain ⟨hN₁,hN₂,hb₁,hb₂,hR₁,hR₂,hall⟩:=hs
  apply pointwise_pair_avoid G (2^(t^L)) (N₁ i) (N₂ i) k hR₁ hR₂ hall
  · intro j y
    have hh := hl j t ((hlev j).trans ht') (N₁ i) hN₁ hb₁ hR₁ hall
      (groupBits y) (by rw [groupBits_length,hR₂]; rfl)
    exact (Nat.mul_le_mul_right _ (by omega : 3*k≤3*k+1)).trans (Nat.le_of_lt hh)
  · intro j x
    have hh := hr j t ((hrev j).trans ht') (N₂ i) hN₂ hb₂ hR₂ hall
      (groupBits x) (by rw [groupBits_length,hR₁]; rfl)
    exact (Nat.mul_le_mul_right _ (by omega : 3*k≤3*k+1)).trans (Nat.le_of_lt hh)

#print axioms eventual_joint_avoidance_succ
#print axioms eventual_joint_avoidance
end
end ATG.GuardedDualPrograms
