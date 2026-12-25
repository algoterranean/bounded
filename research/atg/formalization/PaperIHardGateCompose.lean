import PaperIHardGeneratorBounds

/-! Bare V0: modulus 1 operations carry no information. Inline the exact
joined hard generator into arbitrary actual mixed-gate program circuits,
removing every MOD node. Small gates retain their original incident fan-in.
This is a circuit-composition theorem, not yet a switching lower bound. -/
namespace PaperI.HardNative
open ATG.GuardedGateCompiler ATG.GuardedAdviceEncoding
open PaperI.Native ATG.PaperII
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

def noMod : MG→Prop
  | .const _ | .read _ _=>True
  | .mod _ _ _=>False
  | .neg g=>noMod g
  | .all _ f | .any _ f | .table _ _ f=>∀ i,noMod (f i)

def inlineBare (R : Nat→Nat→MG) : MG→MG
  | .const b=>.const b
  | .read j i=>R j i
  | .neg g=>.neg (inlineBare R g)
  | .all k f=>.all k (fun i=>inlineBare R (f i))
  | .any k f=>.any k (fun i=>inlineBare R (f i))
  | .mod a _ _=>.const (decide (a=0))
  | .table k f c=>.table k f (fun i=>inlineBare R (c i))

theorem inlineBare_exact (R : Nat→Nat→MG) (X : Nat→Nat→Prop) (g : MG) :
    holds 1 X (inlineBare R g)↔holds 1 (fun j i=>holds 1 X (R j i)) g := by
  induction g with
  | const b=>rfl
  | read j i=>rfl
  | neg g ih=>exact not_congr ih
  | all k f ih=>exact forall_congr' ih
  | any k f ih=>exact exists_congr ih
  | mod a k f ih=>simp [inlineBare,holds,eq_comm,Nat.mod_one]
  | table k f c ih=>
    simp only [inlineBare,holds]
    have he : (fun i=>decide (holds 1 X (inlineBare R (c i))))=
       (fun i=>decide (holds 1 (fun j i=>holds 1 X (R j i)) (c i))) := by
      funext i
      by_cases h:holds 1 X (inlineBare R (c i)) <;> simp [h,←ih i]
    rw [he]

theorem inlineBare_depth (R : Nat→Nat→MG) (D : Nat) (hR : ∀ j i,depthBound D (R j i))
    (d : Nat) (g : MG) (h : depthBound d g) : depthBound (D+d) (inlineBare R g) := by
  induction g generalizing d with
  | const b=>cases (D+d) <;> trivial
  | read j i=>exact depth_le (by omega) _ (hR _ _)
  | mod a k f ih=>cases (D+d) <;> trivial
  | neg g ih=>cases d with
    | zero=>exact False.elim h
    | succ d=>exact ih d h
  | all k f ih | any k f ih | table k f c ih=>cases d with
    | zero=>exact False.elim h
    | succ d=>exact fun i=>ih i d (h i)

theorem inlineBare_fan (R : Nat→Nat→MG) (B : Nat) (hR : ∀ j i,fanBound B (R j i))
    (g : MG) (h : fanBound B g) : fanBound B (inlineBare R g) := by
  induction g with
  | const b=>trivial
  | read j i=>exact hR _ _
  | mod a k f ih=>trivial
  | neg g ih=>exact ⟨h.1,ih h.2⟩
  | all k f ih | any k f ih | table k f c ih=>exact ⟨h.1,fun i=>ih i (h.2 i)⟩

theorem inlineBare_small (R : Nat→Nat→MG) (B : Nat) (hR : ∀ j i,smallBound B (R j i))
    (g : MG) (h : smallBound B g) : smallBound B (inlineBare R g) := by
  induction g with
  | const b=>trivial
  | read j i=>exact hR _ _
  | mod a k f ih=>trivial
  | neg g ih=>exact ih h
  | all k f ih | any k f ih=>exact fun i=>ih i (h i)
  | table k f c ih=>exact ⟨h.1,fun i=>ih i (h.2 i)⟩

theorem inlineBare_noMod (R : Nat→Nat→MG) (hR : ∀ j i,noMod (R j i)) (g : MG) :
    noMod (inlineBare R g) := by
  induction g with
  | const b=>trivial
  | read j i=>exact hR _ _
  | mod a k f ih=>trivial
  | neg g ih=>exact ih
  | all k f ih | any k f ih | table k f c ih=>exact ih

/-- Numeric advice is fixed in a finite trial; only its explicitly charged
one-hot data region depends on the genuine generator. -/
def packedGate (L : Layout) (r k : Nat) (a : Nat→Nat) (_ i : Nat) : MG :=
  if i<r then .const true else if i=r then .const false else
  if i<start r then joinedGate L (i-(r+1)) else
  .const (packedBit r k a [] i)

theorem packedGate_exact (L : Layout) (H : Fits L) (r k : Nat) (a : Nat→Nat) (j i : Nat) :
    holds 1 (EdgeInput L.N L.next) (packedGate L r k a j i)↔
      (pack r k a (joined L)).getD i false=true := by
  by_cases hi:i<packSize r k
  · rw [pack_get _ _ _ _ _ hi]
    by_cases h1:i<r
    · simp [packedGate,packedBit,h1,holds]
    · by_cases h2:i=r
      · simp [packedGate,packedBit,h1,h2,holds]
      · by_cases h3:i<start r
        · simp only [packedGate,packedBit,h1,h2,h3,if_true,if_false]
          exact joinedGate_exact L H _ _
        · simp [packedGate,packedBit,h1,h2,h3,holds]
  · have h1 : ¬i<r := by unfold packSize start at hi;omega
    have h2 : i≠r := by unfold packSize start at hi;omega
    have h3 : ¬i<start r := by unfold packSize at hi;omega
    have h4 : ¬i<start r+k*adviceWidth r := by unfold packSize at hi;omega
    have h5 : i≠start r+k*adviceWidth r := by unfold packSize at hi;omega
    simp [packedGate,packedBit,h1,h2,h3,h4,h5,holds,List.getD_eq_getElem?_getD,List.getElem?_eq_none,
      pack_length,hi]

theorem packedGate_independent (L : Layout) (v r k : Nat) (a : Nat→Nat) (j i : Nat) :
    packedGate (nextConst L v) r k a j i=packedGate L r k a j i := by
  simp [packedGate,joinedGate_edge_independent]

theorem packedGate_depth (L : Layout) (r k : Nat) (a : Nat→Nat) (j i : Nat) : depthBound 2 (packedGate L r k a j i) := by
  unfold packedGate
  split <;> try trivial
  split <;> try trivial
  split <;> try trivial
  exact joinedGate_depth _ _

theorem packedGate_fan (L : Layout) (r k : Nat) (a : Nat→Nat) (j i : Nat) : fanBound (max 2 L.N) (packedGate L r k a j i) := by
  unfold packedGate
  split <;> try trivial
  split <;> try trivial
  split <;> try trivial
  exact joinedGate_fan _ _

theorem rowGate_safe (L : Layout) (s i x H : Nat) : noMod (rowGate L s i x) ∧ smallBound H (rowGate L s i x) := by
  unfold rowGate;split
  · constructor <;> intro v c <;> dsimp only <;> split <;> trivial
  · exact ⟨trivial,trivial⟩

theorem codeGate_safe (L : Layout) (x H : Nat) : noMod (codeGate L x) ∧ smallBound H (codeGate L x) := by
  unfold codeGate
  split <;> try exact ⟨trivial,trivial⟩
  split <;> try exact ⟨trivial,trivial⟩
  dsimp only
  split <;> try exact ⟨trivial,trivial⟩
  exact rowGate_safe _ _ _ _ _

theorem pathGate_safe (L : Layout) (x H : Nat) : noMod (pathGate L x) ∧ smallBound H (pathGate L x) := by
  unfold pathGate
  cases (pathWire L).getD x (.fixed false) <;> exact ⟨trivial,trivial⟩

theorem joinedGate_safe (L : Layout) (x H : Nat) : noMod (joinedGate L x) ∧ smallBound H (joinedGate L x) := by
  unfold joinedGate;split
  · exact codeGate_safe _ _ _
  · exact pathGate_safe _ _ _

theorem packedGate_safe (L : Layout) (r k : Nat) (a : Nat→Nat) (j i H : Nat) :
    noMod (packedGate L r k a j i) ∧ smallBound H (packedGate L r k a j i) := by
  unfold packedGate
  split <;> try exact ⟨trivial,trivial⟩
  split <;> try exact ⟨trivial,trivial⟩
  split <;> try exact ⟨trivial,trivial⟩
  exact joinedGate_safe _ _ _

def packedInputGate (L : Layout) (r k : Nat) (a : Nat→Nat) (j i : Nat) : MG :=
  if j=0 then packedGate L r k a j i else .const false

theorem packedInputGate_exact (L : Layout) (F : Fits L) (r k : Nat) (a : Nat→Nat) (j i : Nat) :
    holds 1 (EdgeInput L.N L.next) (packedInputGate L r k a j i)↔inputBits (pack r k a (joined L)) j i := by
  by_cases h:j=0
  · simp [packedInputGate,h,inputBits,packedGate_exact L F,ATG.NonstandardStrings.rawBit,List.getD_eq_getElem?_getD]
  · simp [packedInputGate,h,inputBits,holds]

open ATG.GuardedAdvicePrograms ATG.GuardedResourcePrograms ATG.CoordinateResourcePrograms ATG.NonstandardStrings

/-- The actual named program's output bit compiler, with exact packed
advice input and genuine joined hard source inlined. Its gate syntax
is parameterized by the static layout, not its transition edges. -/
def hardProgramGate (L : Layout) (H : Nat→Nat) (n r k : Nat) (a : Nat→Nat) (t : AProgram) (x : Nat) : MG :=
  inlineBare (packedInputGate L r k a) ((programCompiler 1 H (by decide) (lower t)).str.gate n x)

theorem hardProgramGate_exact (L : Layout) (F : Fits L) (H : Nat→Nat) (n r k : Nat) (a : Nat→Nat) (t : AProgram) (x : Nat)
    (hr : (joined L).length=r) (hk : support t≤k) (ha : ∀ j<k,a j≤T r) (hn : packSize r k≤n+2) :
    holds 1 (EdgeInput L.N L.next) (hardProgramGate L H n r k a t x)↔
      rawBit x (getS (runA 1 H n (joined L) a t)) := by
  let C := (programCompiler 1 H (by decide) (lower t)).str
  unfold hardProgramGate
  rw [inlineBare_exact]
  have he : (fun j i=>holds 1 (EdgeInput L.N L.next) (packedInputGate L r k a j i))=inputBits (pack r k a (joined L)) := by
    funext j i;exact propext (packedInputGate_exact L F r k a j i)
  rw [he]
  exact (C.correct _ _ (by rwa [pack_length]) _).trans (by rw [lower_correct _ _ _ _ _ _ _ hr ha t hk])

theorem hardProgramGate_bounds (L : Layout) (H : Nat→Nat) (n r k : Nat) (a : Nat→Nat) (t : AProgram) (x : Nat) :
    let C := (programCompiler 1 H (by decide) (lower t)).str
    depthBound (2+C.D) (hardProgramGate L H n r k a t x) ∧
    fanBound (max (max 2 L.N) (C.fan n)) (hardProgramGate L H n r k a t x) ∧
    smallBound (H n) (hardProgramGate L H n r k a t x) ∧ noMod (hardProgramGate L H n r k a t x) := by
  let C := (programCompiler 1 H (by decide) (lower t)).str
  change depthBound (2+C.D) _ ∧ fanBound (max (max 2 L.N) (C.fan n)) _ ∧ _ ∧ _
  unfold hardProgramGate
  refine ⟨inlineBare_depth _ 2 (fun j i=>?_) _ _ (C.depth_ok _ _),
    inlineBare_fan _ _ (fun j i=>?_) _ (fan_mono (le_max_right _ _) _ (C.fan_ok _ _)),
    inlineBare_small _ _ (fun j i=>?_) _ (C.small_ok _ _),inlineBare_noMod _ (fun j i=>?_) _⟩
  · unfold packedInputGate;split;exact packedGate_depth _ _ _ _ _ _;trivial
  · unfold packedInputGate;split
    · exact fan_mono (le_max_left _ _) _ (packedGate_fan _ _ _ _ _ _)
    · trivial
  · unfold packedInputGate;split
    · exact (packedGate_safe _ _ _ _ _ _ _).2
    · trivial
  · unfold packedInputGate;split
    · exact (packedGate_safe _ _ _ _ _ _ 0).1
    · trivial

#print axioms rowGate_safe
#print axioms codeGate_safe
#print axioms pathGate_safe
#print axioms joinedGate_safe
#print axioms packedGate_safe
#print axioms packedInputGate_exact
#print axioms hardProgramGate_exact
#print axioms hardProgramGate_bounds
#print axioms inlineBare_exact
#print axioms inlineBare_depth
#print axioms inlineBare_fan
#print axioms inlineBare_small
#print axioms inlineBare_noMod
#print axioms packedGate_exact
#print axioms packedGate_independent
#print axioms packedGate_depth
#print axioms packedGate_fan
end
end PaperI.HardNative
