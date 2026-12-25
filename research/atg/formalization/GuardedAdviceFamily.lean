import GuardedAdvicePrograms
import GuardedGateFamilies

/-! Substitution of numeric advice constants into the actual mixed-gate
family is uniform in the advice values. Only data positions retain read
leaves, and neither depth, ordinary fan-in nor small-gate resource grows. -/
namespace ATG.GuardedAdviceFamily
open ATG.GuardedResourcePrograms ATG.GuardedAdviceEncoding ATG.GuardedAdvicePrograms
open ATG.GuardedGateCompiler ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.CoordinateResourcePrograms (getS Growth growth_const growth_add growth_mul growth_base)
open PaperI.Native
noncomputable section

def plug (R : Nat→Nat→MG) : MG→MG
  | .const b=>.const b
  | .read j i=>R j i
  | .neg g=>.neg (plug R g)
  | .all k f=>.all k (fun i=>plug R (f i))
  | .any k f=>.any k (fun i=>plug R (f i))
  | .mod a k f=>.mod a k (fun i=>plug R (f i))
  | .table k f g=>.table k f (fun i=>plug R (g i))

theorem plug_correct (m : Nat) (X Y : Nat→Nat→Prop) (R : Nat→Nat→MG)
    (h : ∀ j i,holds m X (R j i)↔Y j i) (g : MG) :
    holds m X (plug R g)↔holds m Y g := by
  classical
  induction g with
  | const=>rfl
  | read j i=>exact h j i
  | neg g ih=>exact not_congr ih
  | all k f ih=>exact forall_congr' ih
  | any k f ih=>exact exists_congr ih
  | mod a k f ih=>simp only [plug,holds,ih]
  | table k f g ih=>simp only [plug,holds,ih]

theorem plug_depth (R : Nat→Nat→MG) (h : ∀ j i,depthBound 0 (R j i))
    (g : MG) (d : Nat) (hg : depthBound d g) : depthBound d (plug R g) := by
  induction g generalizing d with
  | const=>exact hg
  | read j i=>exact depth_le (Nat.zero_le _) _ (h j i)
  | neg g ih=>cases d <;> first | exact False.elim hg | exact ih _ hg
  | all k f ih | any k f ih | mod a k f ih | table k f g ih=>
    cases d
    · exact False.elim hg
    · exact fun i=>ih i _ (hg i)

theorem plug_fan (R : Nat→Nat→MG) (B : Nat) (h : ∀ j i,fanBound B (R j i))
    (g : MG) (hg : fanBound B g) : fanBound B (plug R g) := by
  induction g with
  | const=>exact hg
  | read j i=>exact h j i
  | neg g ih=>exact ⟨hg.1,ih hg.2⟩
  | all k f ih | any k f ih | mod a k f ih | table k f g ih=>
    exact ⟨hg.1,fun i=>ih i (hg.2 i)⟩

theorem plug_small (R : Nat→Nat→MG) (B : Nat) (h : ∀ j i,smallBound B (R j i))
    (g : MG) (hg : smallBound B g) : smallBound B (plug R g) := by
  induction g with
  | const=>exact hg
  | read j i=>exact h j i
  | neg g ih=>exact ih hg
  | all k f ih | any k f ih | mod a k f ih=>exact fun i=>ih i (hg i)
  | table k f g ih=>exact ⟨hg.1,fun i=>ih i (hg.2 i)⟩

def safeInput (n r k : Nat) (a : Nat→Nat) (X : Bits) : Bits :=
  if packSize r k≤n+2 then pack r k a X else []

theorem safe_length (n r k : Nat) (a : Nat→Nat) (X : Bits) :
    (safeInput n r k a X).length≤n+2 := by
  unfold safeInput
  split
  · rwa [pack_length]
  · simp

def readInput (n r k : Nat) (a : Nat→Nat) (j i : Nat) : MG :=
  if j≠0 ∨ ¬packSize r k≤n+2 then .const false else
  if r < i ∧ i < start r then .read 0 (i-(r+1))
  else .const (packedBit r k a [] i && decide (i<packSize r k))

theorem readInput_correct (m n r k : Nat) (a : Nat→Nat) (X : Bits) (j i : Nat) :
    holds m (inputBits X) (readInput n r k a j i) ↔ inputBits (safeInput n r k a X) j i := by
  unfold readInput
  by_cases hj:j=0
  · subst j
    by_cases hp:packSize r k≤n+2
    · simp only [hp,not_true_eq_false,ne_eq,not_true_eq_false,or_self,if_false,safeInput,if_true]
      by_cases hd:r < i ∧ i < start r
      · simp only [hd,if_true,holds,inputBits,true_and]
        have he : i-(r+1)<r := by have h:=hd.2;unfold start at h;omega
        have hi : r+1+(i-(r+1))=i := by omega
        have hb := data_bit r k a X (i-(r+1)) he
        rw [hi] at hb
        exact hb.symm
      · simp only [hd,if_false,holds,inputBits,true_and,Bool.and_eq_true,decide_eq_true_eq]
        by_cases hi:i<packSize r k
        · simp only [hi,and_true]
          rw [show rawBit i (pack r k a X) ↔ packedBit r k a X i=true from by
            change (pack r k a X).getD i false=true ↔ _
            rw [pack_get _ _ _ _ _ hi]]
          by_cases h0:i<r
          · simp [packedBit,h0]
          · by_cases h1:i=r
            · simp [packedBit,h1]
            · have h2 : ¬i<start r := by intro h;exact hd ⟨by omega,h⟩
              simp [packedBit,h0,h1,h2]
        · exact ⟨fun h=>(hi h.2).elim,fun h=>(hi (by have hh:=rawBit_lt h; rwa [pack_length] at hh)).elim⟩
    · simp [safeInput,hp,holds,inputBits,rawBit]
  · simp [hj,holds,inputBits]

theorem readInput_bounds (n r k : Nat) (a : Nat→Nat) (j i B J : Nat) :
    depthBound 0 (readInput n r k a j i) ∧
      fanBound B (readInput n r k a j i) ∧ smallBound J (readInput n r k a j i) := by
  unfold readInput
  split
  · exact ⟨trivial,trivial,trivial⟩
  · split <;> exact ⟨trivial,trivial,trivial⟩

/-- Uniform in EVERY numeric assignment a, not just a fixed assignment
or a separately compiled constant value. Out-of-budget host sizes
use the explicit empty padding fallback. -/
def adviceFamily {m : Nat} {H r : Nat→Nat} {A : Type} {P : Nat→Bits→A→Prop}
    (F : Family m H P) (k : Nat) :
    Family m H (fun n X (z : (Nat→Nat)×A)=>P n (safeInput n (r n) k z.1 X) z.2) where
  gate n z := plug (readInput n (r n) k z.1) (F.gate n z.2)
  D := F.D
  fan := F.fan
  growth := F.growth
  depth_ok n z := plug_depth _ (fun j i=>(readInput_bounds n (r n) k z.1 j i (F.fan n) (H n)).1) _ _ (F.depth_ok n z.2)
  fan_ok n z := plug_fan _ _ (fun j i=>(readInput_bounds n (r n) k z.1 j i (F.fan n) (H n)).2.1) _ (F.fan_ok n z.2)
  small_ok n z := plug_small _ _ (fun j i=>(readInput_bounds n (r n) k z.1 j i (F.fan n) (H n)).2.2) _ (F.small_ok n z.2)
  correct n X _ z := (plug_correct _ _ _ _ (readInput_correct m n (r n) k z.1 X) _).trans
    (F.correct n _ (safe_length n (r n) k z.1 X) z.2)

theorem adviceFamily_actual_output (m : Nat) (H r : Nat→Nat) (hm : 0<m) (t : AProgram) (k : Nat)
    (hk : support t≤k) (n : Nat) (X : Bits) (a : Nat→Nat)
    (hX : X.length=r n) (hpack : packSize (r n) k≤n+2) (ha : ∀ j<k,a j≤T (r n)) (w : Nat) :
    holds m (inputBits X)
      ((adviceFamily (r:=r) (programCompiler m H hm (lower t)).str k).gate n (a,w)) ↔
    rawBit w (getS (runA m H n X a t)) := by
  have hx : X.length≤n+2 := hX ▸ (by unfold packSize start at hpack;omega)
  rw [(adviceFamily (r:=r) (programCompiler m H hm (lower t)).str k).correct n X hx]
  simp only [safeInput,if_pos hpack]
  rw [lower_correct m H n (r n) k a X hX ha t hk]

#print axioms plug_correct
#print axioms plug_depth
#print axioms plug_fan
#print axioms plug_small
#print axioms safe_length
#print axioms readInput_correct
#print axioms readInput_bounds
#print axioms adviceFamily_actual_output
end
end ATG.GuardedAdviceFamily
