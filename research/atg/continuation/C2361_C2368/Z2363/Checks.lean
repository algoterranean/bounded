import Init
namespace Z2363

theorem denseHasSamples (actual sample tau : Nat)
    (hdense : tau≤actual) (happrox : 4*actual≤4*sample+tau) :
    3*tau≤4*sample := by omega

theorem samplesSoundDense (actual sample tau : Nat)
    (hcert : 3*tau≤4*sample) (happrox : 4*sample≤4*actual+tau) :
    tau≤2*actual := by omega

theorem boundHeavySound (seen actual threshold : Nat)
    (sub : seen≤actual) (hit : threshold≤seen) : threshold≤actual :=
  Nat.le_trans hit sub

theorem sameParameterJoint (s v : Bool) (h : s&&v=true) : s=true ∧ v=true := by
  cases s <;> cases v <;> simp_all

theorem delayedPositiveBlocks (K : Nat→Nat) (s n : Nat)
    (hs : s<n) (hk : K n≤K s)
    (permit : s<n→K s<K n) : False :=
  Nat.not_lt_of_le hk (permit hs)

theorem denseTrim (mass bad tau : Nat)
    (large : 4*tau≤mass) (small : bad≤tau) : 3*tau≤mass-bad := by omega

theorem firstFixedPrefix (p cap : Nat) (h : p≤cap) : p≤cap := h

#print axioms denseHasSamples
#print axioms samplesSoundDense
#print axioms boundHeavySound
#print axioms sameParameterJoint
#print axioms delayedPositiveBlocks
#print axioms denseTrim
#print axioms firstFixedPrefix
end Z2363
