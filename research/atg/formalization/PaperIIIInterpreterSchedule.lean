import PaperIIINativePhysicalCover
import TV0ActualMCVP

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
open ATG.GuardedResourcePrograms
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
open Classical

def gateBands (M : Model) (g : M.Num) : List M.Num := [M.one,g,g,M.one]
def gateSize (M : Model) (g : M.Num) := sumM M (gateBands M g)
def layerBands (M : Model) (g : M.Num) : List M.Num := [M.mul g (gateSize M g),g,M.one]
def layerSize (M : Model) (g : M.Num) := sumM M (layerBands M g)
def streamBands (M : Model) (g d : M.Num) : List M.Num := [g,g,M.mul d (layerSize M g)]
def streamSize (M : Model) (g d : M.Num) := sumM M (streamBands M g d)

inductive Slot (M : Model) where
  | load (x : M.Num)
  | rewindInit (x : M.Num)
  | beginGate (z x : M.Num)
  | readGate (z x u : M.Num)
  | rewindGate (z x u : M.Num)
  | putGate (z x : M.Num)
  | rewindDest (z u : M.Num)
  | swap (z : M.Num)

def SlotWell (M : Model) (g d : M.Num) : Slot M → Prop
  | .load x | .rewindInit x => strict M x g
  | .beginGate z x | .putGate z x => strict M z d ∧ strict M x g
  | .readGate z x u | .rewindGate z x u => strict M z d ∧ strict M x g ∧ strict M u g
  | .rewindDest z u => strict M z d ∧ strict M u g
  | .swap z => strict M z d

def gateAddr (M : Model) (g x j : M.Num) := M.add (M.mul x (gateSize M g)) j
def layerAddr (M : Model) (g z j : M.Num) := M.add (M.add g g) (M.add (M.mul z (layerSize M g)) j)

def slotAddr (M : Model) (g : M.Num) : Slot M → M.Num
  | .load x => x
  | .rewindInit x => M.add g x
  | .beginGate z x => layerAddr M g z (gateAddr M g x M.zero)
  | .readGate z x u => layerAddr M g z (gateAddr M g x (M.add M.one u))
  | .rewindGate z x u => layerAddr M g z (gateAddr M g x (M.add M.one (M.add g u)))
  | .putGate z x => layerAddr M g z (gateAddr M g x (M.add M.one (M.add g (M.add g M.zero))))
  | .rewindDest z u => layerAddr M g z (M.add (M.mul g (gateSize M g)) u)
  | .swap z => layerAddr M g z (M.add (M.mul g (gateSize M g)) (M.add g M.zero))

def opcode (M : Model) (I G E : M.Str) : Slot M → Nat
  | .load x => if M.bit x I then 1 else 0
  | .rewindInit _ => 2
  | .beginGate z x => if M.bit (pairM M (suc M z) x) G then 4 else 3
  | .readGate z x u => if M.bit (pairM M (pairM M z u) x) E then 6 else 5
  | .rewindGate _ _ _ => 2
  | .putGate _ _ => 7
  | .rewindDest _ _ => 8
  | .swap _ => 9

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem onePos : strict M M.zero M.one := by
  rw [← nv_one F HV s]
  exact nv_strict F 0 1 (by decide)

theorem gate_positive (g : M.Num) : strict M M.zero (gateSize M g) := by
  unfold gateSize gateBands sumM
  exact strict_le_trans F HV s _ _ _ (onePos F HV s) (F.B8 _ _)

theorem layer_positive (g : M.Num) : strict M M.zero (layerSize M g) := by
  have h : Located M (layerBands M g) (M.add (M.mul g (gateSize M g)) (M.add g M.zero)) 2 M.zero :=
    ⟨M.add g M.zero,rfl,M.zero,rfl,rfl,onePos F HV s⟩
  exact le_strict_trans F HV s _ _ _ (F.B9 _) (located_bound F HV s _ _ _ _ h)

theorem rect_inside_strict (i r j k : M.Num) (hi : strict M i r) (hj : strict M j k) :
    strict M (M.add (M.mul i k) j) (M.mul r k) := by
  have ht := rect_inside_general F HV s i i j k (le_refl F _) hj
  exact strict_le_trans F HV s _ _ _ ht (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ hi))

theorem gate_pos (g : M.Num) (k : Nat) (u : M.Num) (x : M.Num) (h : Located M (gateBands M g) x k u) :
    strict M x (gateSize M g) := located_bound F HV s _ _ _ _ h

theorem layer_gate_loc (g x j : M.Num) (hx : strict M x g) (hj : strict M j (gateSize M g)) :
    Located M (layerBands M g) (gateAddr M g x j) 0 (gateAddr M g x j) :=
  ⟨rfl,rect_inside_strict F HV s _ _ _ _ hx hj⟩

theorem layer_loc (g d z j : M.Num) (hz : strict M z d) (hj : strict M j (layerSize M g)) :
    Located M (streamBands M g d) (layerAddr M g z j) 2 (M.add (M.mul z (layerSize M g)) j) := by
  refine ⟨M.add g (M.add (M.mul z (layerSize M g)) j),?_,_,rfl,rfl,rect_inside_strict F HV s _ _ _ _ hz hj⟩
  unfold layerAddr
  rw [add_assoc F HV s]

theorem gateBegin_loc (g : M.Num) : Located M (gateBands M g) M.zero 0 M.zero :=
  ⟨rfl,onePos F HV s⟩
theorem gateRead_loc (g u : M.Num) (hu : strict M u g) :
    Located M (gateBands M g) (M.add M.one u) 1 u := ⟨u,rfl,rfl,hu⟩
theorem gateRewind_loc (g u : M.Num) (hu : strict M u g) :
    Located M (gateBands M g) (M.add M.one (M.add g u)) 2 u :=
  ⟨M.add g u,rfl,u,rfl,rfl,hu⟩
theorem gatePut_loc (g : M.Num) :
    Located M (gateBands M g) (M.add M.one (M.add g (M.add g M.zero))) 3 M.zero :=
  ⟨M.add g (M.add g M.zero),rfl,M.add g M.zero,rfl,M.zero,rfl,rfl,onePos F HV s⟩

theorem slot_bound (g d : M.Num) (S : Slot M) (h : SlotWell M g d S) :
    strict M (slotAddr M g S) (streamSize M g d) := by
  cases S with
  | load x => exact located_bound F HV s _ _ 0 x ⟨rfl,h⟩
  | rewindInit x => exact located_bound F HV s _ _ 1 x ⟨x,rfl,rfl,h⟩
  | beginGate z x =>
    exact located_bound F HV s _ _ 2 _ (layer_loc F HV s _ _ _ _ h.1
      (located_bound F HV s _ _ 0 _ (layer_gate_loc F HV s _ _ _ h.2
        (gate_pos F HV s _ 0 _ _ (gateBegin_loc F HV s g)))))
  | readGate z x u =>
    exact located_bound F HV s _ _ 2 _ (layer_loc F HV s _ _ _ _ h.1
      (located_bound F HV s _ _ 0 _ (layer_gate_loc F HV s _ _ _ h.2.1
        (gate_pos F HV s _ 1 _ _ (gateRead_loc F HV s g u h.2.2)))))
  | rewindGate z x u =>
    exact located_bound F HV s _ _ 2 _ (layer_loc F HV s _ _ _ _ h.1
      (located_bound F HV s _ _ 0 _ (layer_gate_loc F HV s _ _ _ h.2.1
        (gate_pos F HV s _ 2 _ _ (gateRewind_loc F HV s g u h.2.2)))))
  | putGate z x =>
    exact located_bound F HV s _ _ 2 _ (layer_loc F HV s _ _ _ _ h.1
      (located_bound F HV s _ _ 0 _ (layer_gate_loc F HV s _ _ _ h.2
        (gate_pos F HV s _ 3 _ _ (gatePut_loc F HV s g)))))
  | rewindDest z u =>
    exact located_bound F HV s _ _ 2 _ (layer_loc F HV s _ _ _ _ h.1
      (located_bound F HV s _ _ 1 u ⟨u,rfl,rfl,h.2⟩))
  | swap z =>
    exact located_bound F HV s _ _ 2 _ (layer_loc F HV s _ _ _ _ h
      (located_bound F HV s _ _ 2 M.zero ⟨M.add g M.zero,rfl,M.zero,rfl,rfl,onePos F HV s⟩))

omit F HV s in
theorem opcode_range (I G E : M.Str) (S : Slot M) : opcode M I G E S<10 := by
  classical
  cases S <;> simp [opcode] <;> split <;> decide

#print axioms gate_positive
#print axioms layer_positive
#print axioms rect_inside_strict
#print axioms gate_pos
#print axioms layer_gate_loc
#print axioms layer_loc
#print axioms slot_bound
#print axioms opcode_range
end
end ATGPaperIIIInterpreterSchedule
