import Std
namespace D2226

-- Literal bit-copy templates for fixed-length actual records. A source
-- template is not a general FP circuit; all variable cells select one
-- original marked assignment bit.
inductive Cell (I : Type) where
  | constant : Bool→Cell I
  | copy : I→Cell I

def read {I : Type} (a : I→Bool) : Cell I→Bool
  | .constant b => b
  | .copy i => a i

def instantiate {I : Type} (a : I→Bool) (P : List (Cell I)) : List Bool :=
  P.map (read a)

theorem inst_length {I : Type} (a : I→Bool) (P : List (Cell I)) :
    (instantiate a P).length=P.length := by simp [instantiate]

theorem inst_append {I : Type} (a : I→Bool) (P Q : List (Cell I)) :
    instantiate a (P++Q)=instantiate a P++instantiate a Q := by
  simp [instantiate]

theorem inst_const {I : Type} (a : I→Bool) (P : List Bool) :
    instantiate a (P.map Cell.constant)=P := by
  induction P with
  | nil => rfl
  | cons b bs ih => simp [instantiate,read] at *; exact ih

-- Same chronological indefinite sequence of unary length frames as
-- actual G2012: preserve zero payload bits and append one high marker.
def frame (P : List Bool) : List Bool :=
  List.replicate P.length true ++ [false] ++ P

def frameTemplate {I : Type} (P : List (Cell I)) : List (Cell I) :=
  List.replicate P.length (.constant true) ++ [.constant false] ++ P

theorem frame_inst {I : Type} (a : I→Bool) (P : List (Cell I)) :
    instantiate a (frameTemplate P)=frame (instantiate a P) := by
  simp [frameTemplate,frame,instantiate,read]

def packet {I : Type} (fields : List (List (Cell I))) : List (Cell I) :=
  fields.flatMap frameTemplate ++ [.constant true]

def packetWord (fields : List (List Bool)) : List Bool :=
  fields.flatMap frame ++ [true]

theorem packet_inst {I : Type} (a : I→Bool) (fields : List (List (Cell I))) :
    instantiate a (packet fields)=packetWord (fields.map (instantiate a)) := by
  unfold packet packetWord
  rw [inst_append]
  congr 1
  induction fields with
  | nil => rfl
  | cons P Ps ih =>
    rw [List.flatMap_cons,List.map_cons,List.flatMap_cons,inst_append,frame_inst,ih]

-- Literal disjunction branch 1 witness: selector, fixed G block zeros,
-- original assignment, high marker. No A-dependent native trajectory.
def branchWitness {I : Type} (gWidth : Nat) (is : List I) : List (Cell I) :=
  [.constant true] ++ List.replicate gWidth (.constant false) ++
  is.map Cell.copy ++ [.constant true]

theorem branch_inst {I : Type} (a : I→Bool) (gWidth : Nat) (is : List I) :
    instantiate a (branchWitness gWidth is)=
      [true]++List.replicate gWidth false++is.map a++[true] := by
  simp [branchWitness,instantiate,read]

-- Actual five-field YES packet with fixed binary elapsed record, sign,
-- fixed genuine trace and clock, and only variable branch witness.
def yesPacket {I : Type} (elapsed trace clock : List Bool)
    (gWidth : Nat) (is : List I) : List (Cell I) :=
  packet [elapsed.map Cell.constant,[.constant true],trace.map Cell.constant,
    clock.map Cell.constant,branchWitness gWidth is]

theorem yes_packet_inst {I : Type} (a : I→Bool) (elapsed trace clock : List Bool)
    (gWidth : Nat) (is : List I) :
    instantiate a (yesPacket elapsed trace clock gWidth is) =
      packetWord [elapsed,[true],trace,clock,[true]++List.replicate gWidth false++is.map a++[true]] := by
  rw [yesPacket,packet_inst]
  simp [instantiate,read,branchWitness,Function.comp_def]

theorem copy_at {I : Type} (a : I→Bool) (P : List (Cell I)) (j : Nat)
    (i : I) (h : P[j]?=some (.copy i)) :
    (instantiate a P)[j]?=some (a i) := by
  simp [instantiate,List.getElem?_map,h,read]

theorem constant_views {I : Type} (a b : I→Bool) (P : List (Cell I))
    (h : ∀ x∈P, ∃ v, x=.constant v) :
    instantiate a P=instantiate b P := by
  unfold instantiate
  apply List.map_congr_left
  intro x hx
  obtain ⟨v,rfl⟩:=h x hx
  rfl

-- Any affine projection of actual copied record bits pulls back to a
-- fixed affine observation of the raw assignment. No hidden nonlinear
-- source dependence enters via physical record framing.
def parity (bs : List Bool) : Bool := bs.foldr xor false
def variableBit {I : Type} (a : I→Bool) : Cell I→Bool
  | .constant _ => false
  | .copy i => a i
def constantBit {I : Type} : Cell I→Bool
  | .constant b => b
  | .copy _ => false

theorem affine_read_split {I : Type} (a : I→Bool) (P : List (Cell I)) :
    parity (instantiate a P)=
      xor (parity (P.map (variableBit a))) (parity (P.map constantBit)) := by
  induction P with
  | nil => rfl
  | cons x xs ih =>
    simp only [instantiate,List.map_cons,parity,List.foldr_cons] at *
    rw [ih]
    cases x with
    | constant b =>
      simp only [read,variableBit,constantBit]
      cases b <;> cases List.foldr xor false (List.map (variableBit a) xs) <;>
        cases List.foldr xor false (List.map constantBit xs) <;> rfl
    | copy i =>
      simp only [read,variableBit,constantBit]
      cases a i <;> cases List.foldr xor false (List.map (variableBit a) xs) <;>
        cases List.foldr xor false (List.map constantBit xs) <;> rfl

-- Paired source count: a fixed copied baseline verifier output is itself
-- the mixed Val predicate. Reading a single bit is NOT a one-sided
-- observation merely because its address is fixed.
theorem baseline_copy_is_val {I : Type} (a : I→Bool) (P : List (Cell I))
    (j : Nat) (i : I) (v : Bool)
    (hcopy : P[j]?=some (.copy i)) (hv : a i=v) :
    (instantiate a P)[j]?=some v := by rw [copy_at a P j i hcopy,hv]

-- The actual universal count gadget has exactly 2+2Val complete
-- assignments. Selecting chart by its own fixed copied verifier output
-- kills the whole diagnostic count modulo four but not the companion.
def gateNeutral (v : Bool) : Nat := if v then 1 else 0
def gateDiagnostic (v : Bool) : Nat := if v then 4 else 0

theorem gate_diagnostic_zero (v : Bool) : gateDiagnostic v % 4=0 := by
  cases v <;> decide

theorem gate_companion_exact (v : Bool) : gateNeutral v % 2 = v.toNat := by
  cases v <;> decide

theorem gate_compensated_support (v : Bool) :
    (gateDiagnostic v+4-2*gateNeutral v)%4 = 2*v.toNat := by
  cases v <;> decide

#print axioms gate_diagnostic_zero
#print axioms gate_companion_exact
#print axioms gate_compensated_support
#print axioms inst_length
#print axioms inst_const
#print axioms frame_inst
#print axioms packet_inst
#print axioms branch_inst
#print axioms yes_packet_inst
#print axioms copy_at
#print axioms constant_views
#print axioms affine_read_split
#print axioms baseline_copy_is_val
end D2226
