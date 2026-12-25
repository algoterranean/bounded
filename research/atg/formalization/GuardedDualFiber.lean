import GuardedShiftMenu

/-! Actual checked dual program on each translated group input: no
approximated or unverified native reply enters the shift menu. -/
namespace ATG.GuardedDualPrograms
open ATG.GuardedOrbitCover ATG.GuardedGateCompiler ATG.CoordinateResourcePrograms
open ATG.CanonicalStrings ATG.NonstandardStrings ATGPaperIIIModSyntax ATGPaperIIIModTheory
open scoped BigOperators
noncomputable section

def targetPrime (G : DualParams) (side : Bool) := if side then G.q else G.p
def targetLen (G : DualParams) (side : Bool) (n : Nat) := if side then G.rightN n else G.leftN n
def otherLen (G : DualParams) (side : Bool) (n : Nat) := targetLen G (!side) n

theorem joinedInput_length (fixed varying : List Bool) (side : Bool) :
    (joinedInput fixed varying side).length=fixed.length+varying.length := by
  cases side <;> simp [joinedInput,Nat.add_comm]

theorem sideX_joined (G : DualParams) (side : Bool) (n : Nat)
    (fixed varying : List Bool)
    (hf : fixed.length=otherLen G side n) (hv : varying.length=targetLen G side n) :
    sideX G side n (joinedInput fixed varying side)=trim varying := by
  cases side <;> simp_all [sideX,targetLen,otherLen,joinedInput,sliceInput]
  · rw [←hv]
    simp

def fiberSuccess (G : DualParams) (side : Bool) (n : Nat)
    (fixed varying : List Bool) (w : DProgram) : Prop :=
  ModLocal (targetPrime G side) (sideR G side n) (sideX G side n (joinedInput fixed varying side))
    (getS (runD G n (joinedInput fixed varying side) w))

theorem actual_menu_hyp (G : DualParams) (side flip : Bool)
    (hp : 0<G.p) (hq : 0<G.q) (hm : 0<targetPrime G side)
    (n N : Nat) [NeZero (targetPrime G side)]
    (fixed : List Bool) (w : DProgram)
    (hf : fixed.length=otherLen G side n)
    (hN : N*(targetPrime G side-1)=targetLen G side n)
    (hcap : G.leftN n+G.rightN n≤n+2) :
    ∀ y : Fin N→ZMod (targetPrime G side),∀ a : ZMod (targetPrime G side),
      holds (char G flip) (inputBits (joinedInput fixed (groupBits y) side))
        ((checkedTargetFamily G flip side (targetPrime G side) hp hq hm w).gate n a.val) ↔
      fiberSuccess G side n fixed (groupBits y) w ∧ (∑ i,y i)=a := by
  intro y a
  have hv : (groupBits y).length=targetLen G side n := (groupBits_length ..).trans hN
  have hlen : (joinedInput fixed (groupBits y) side).length≤n+2 := by
    rw [joinedInput_length,hf,hv]
    cases side <;> simp_all [targetLen,otherLen] <;> omega
  have hr : sideR G side n = N*(targetPrime G side-1) := by
    unfold sideR
    rw [←hN] at hv
    have hb : targetLen G side n≤n+2 := by
      cases side <;> simp_all [targetLen] <;> omega
    change min (targetLen G side n) (n+2)=_
    rw [min_eq_left hb,←hN]
  have hx := sideX_joined G side n fixed (groupBits y) hf hv
  rw [(checkedTargetFamily G flip side (targetPrime G side) hp hq hm w).correct _ _ hlen]
  change (fiberSuccess G side n fixed (groupBits y) w ∧ a.val<targetPrime G side ∧ _) ↔ _
  constructor
  · rintro ⟨h,ha,hbit⟩
    refine ⟨h,?_⟩
    unfold fiberSuccess at h
    rw [hr,hx] at h
    rw [hr] at hbit
    exact (checked_group_residue y _ a h).mp hbit
  · rintro ⟨h,he⟩
    refine ⟨h,ZMod.val_lt _,?_⟩
    unfold fiberSuccess at h
    rw [hr,hx] at h
    rw [hr]
    exact (checked_group_residue y _ a h).mpr he

#print axioms joinedInput_length
#print axioms sideX_joined
#print axioms actual_menu_hyp
end
end ATG.GuardedDualPrograms
