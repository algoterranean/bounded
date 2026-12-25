import PaperIHardPortfolioAssembly

/-! Uniform integer fan/depth bounds across every bounded-advice choice
and every graph, for a finite fixed list of actual named programs.
The actual portfolio repeats a fixed compiler syntax, so its depth does
not depend on the number or values of the advice alternatives. -/
namespace PaperI.HardNative
open ATG.GuardedGateCompiler ATG.GuardedAdvicePrograms ATG.GuardedAdviceEncoding
open ATG.CoordinateResourcePrograms ATG.GuardedResourcePrograms
noncomputable section
set_option maxHeartbeats 1000000

theorem advicePortfolio_uniform_bounds (H:Nat→Nat) {c:Nat} (P:Fin c→AProgram) (a:Nat) :
    ∃ d b:Nat,1≤b ∧ ∀ t≥1,∀ n r k m:Nat,∀ L:Layout,
      ∀ idx:Fin m→Fin c,∀ A:Fin m→Nat→Nat,
      n+2≤2^(a*t)→m≤2^(a*t)→L.N≤2^t→L.k≤2^t→∀ v:Nat,
      depthBound d (advicePortfolio L H n r k (fun i=>P (idx i)) A v) ∧
      fanBound (2^(b*t)) (advicePortfolio L H n r k (fun i=>P (idx i)) A v) ∧
      noMod (advicePortfolio L H n r k (fun i=>P (idx i)) A v) ∧
      smallBound (H n) (advicePortfolio L H n r k (fun i=>P (idx i)) A v) := by
  classical
  let D (i:Fin c) := (programCompiler 1 H (by decide) (lower (P i))).str.D
  let fan (i:Fin c) := (programCompiler 1 H (by decide) (lower (P i))).str.fan
  have growth_fan (i:Fin c) : Growth (fan i) :=
    (programCompiler 1 H (by decide) (lower (P i))).str.growth
  let E (i:Fin c) := Classical.choose (growth_fan i)
  let d₀:=Finset.univ.sup D
  let e:=Finset.univ.sup E
  let b:=max 1 (max a (a*e))
  have hd (i:Fin c) : D i≤d₀ := Finset.le_sup (f:=D) (Finset.mem_univ i)
  have he (i:Fin c) : E i≤e := Finset.le_sup (f:=E) (Finset.mem_univ i)
  refine ⟨2+d₀+10,b,le_max_left _ _,?_⟩
  intro t ht n r k m L idx A hn hm hN hk v
  let B:=2^(b*t)
  have hb:1≤b:=le_max_left _ _
  have hab:a≤b:=(le_max_left _ _).trans (le_max_right _ _)
  have haeb:a*e≤b:=(le_max_right _ _).trans (le_max_right _ _)
  have htB:2^t≤B:=Nat.pow_le_pow_right (by decide) (by
    change t≤b*t
    simpa using Nat.mul_le_mul_right t hb)
  have h2:2≤B:=(by simpa using Nat.pow_le_pow_right (by decide : 0<2) ht : 2≤2^t).trans htB
  have hmB:m≤B:=hm.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right t hab))
  have hf (i:Fin c):fan i n≤B := by
    have hh:fan i n≤(n+2)^(E i):=Classical.choose_spec (growth_fan i) n
    calc
      _ ≤ (n+2)^(E i):=hh
      _ ≤ (n+2)^e:=Nat.pow_le_pow_right (by omega) (he i)
      _ ≤ (2^(a*t))^e:=Nat.pow_le_pow_left hn _
      _ = 2^((a*e)*t):=by rw [←pow_mul]; congr 1;ring
      _ ≤ B:=Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right t haeb)
  have hDb (i:Fin m) (x:Nat):depthBound (2+d₀) (hardProgramGate L H n r k (A i) (P (idx i)) x) := by
    have h:=hardProgramGate_bounds L H n r k (A i) (P (idx i)) x
    exact depth_le (Nat.add_le_add_left (hd (idx i)) 2) _ h.1
  have hFb (i:Fin m) (x:Nat):fanBound B (hardProgramGate L H n r k (A i) (P (idx i)) x) := by
    have h:=hardProgramGate_bounds L H n r k (A i) (P (idx i)) x
    exact fan_mono (max_le (max_le h2 (hN.trans htB)) (hf (idx i))) _ h.2.1
  obtain ⟨hD,hB⟩:=endpointPortfolio_bounds L (fun i=>hardProgramGate L H n r k (A i) (P (idx i)))
    (2+d₀) B hDb h2 (hN.trans htB) (hk.trans htB) hmB hFb v
  exact ⟨hD,hB,advicePortfolio_safe L H n r k (fun i=>P (idx i)) A v⟩

#print axioms advicePortfolio_uniform_bounds
end
end PaperI.HardNative
