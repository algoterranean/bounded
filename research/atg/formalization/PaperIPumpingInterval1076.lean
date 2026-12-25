import PaperIPumpingShiftOrder1075
import PaperIPumpingCopyOriginUnique1075
import PaperIPumpingPartition1075

namespace ATG.PaperIPumpingInterval1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIBitGuardModel
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingContextShift1075
open ATG.PaperIPumpingRebase1075 ATG.PaperIPumpingRepeatBlocks1075

inductive Piece where
  | prefix | left | middle | right | suffix
  deriving DecidableEq

def block (M:Model)(k u v x y z:M.Num):Piece→Block M
  | .prefix => ⟨M.zero,M.zero,u,M.one⟩
  | .left => ⟨u,u,v,k⟩
  | .middle => ⟨leftAt M u v k,first M u v,x,M.one⟩
  | .right => ⟨M.add (leftAt M u v k) x,mid M u v x,y,k⟩
  | .suffix => ⟨rightAt M u v x y k k,last M u v x y,z,M.one⟩

def Point (M:Model)(k u v x y z:M.Num)(p:Piece)(j a b:M.Num):Prop :=
  let B:=block M k u v x y z p
  strict M j B.copies ∧ ∃ t,M.le t B.len ∧ M.add B.src t=a ∧
    M.add (M.add B.out (M.mul j B.len)) t=b

def SpanMap (M:Model)(k u v x y z:M.Num)(p p':Piece)(j j' i h i' h':M.Num):Prop :=
  Point M k u v x y z p j i i' ∧ Point M k u v x y z p' j' h h'

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem block_mem (k u v x y z:M.Num)(p:Piece):
    block M k u v x y z p∈blocks M k u v x y z := by
  cases p <;> simp [block,blocks,leftAt,first,mid,last,rightAt]

theorem point_rebase (k u v x y z:M.Num)(p:Piece)(j a b:M.Num)
    (H:Point M k u v x y z p j a b):
    Rebase M (block M k u v x y z p).src
      (M.add (block M k u v x y z p).out (M.mul j (block M k u v x y z p).len)) a b :=
  ⟨_,H.2.choose_spec.2.1,H.2.choose_spec.2.2⟩

theorem point_create (k u v x y z:M.Num)(p:Piece)(j a:M.Num)
    (hj:strict M j (block M k u v x y z p).copies)
    (hl:M.le (block M k u v x y z p).src a)
    (hh:M.le a (M.add (block M k u v x y z p).src (block M k u v x y z p).len)):
    ∃ b,Point M k u v x y z p j a b := by
  obtain ⟨t,ht⟩:=(le_difference A HV ss _ _).mp hl
  have hT:=le_cancel_add_left A HV ss _ _ _ (ht.symm ▸ hh)
  exact ⟨_,hj,t,hT,ht,rfl⟩

theorem point_unique (k u v x y z:M.Num)(p:Piece)(j a b c:M.Num)
    (H:Point M k u v x y z p j a b)(H':Point M k u v x y z p j a c):b=c :=
  rebase_unique A HV ss _ _ _ _ _ (point_rebase A HV ss k u v x y z p j a b H)
    (point_rebase A HV ss k u v x y z p j a c H')

theorem point_source (k u v x y z:M.Num)(p:Piece)(j a b:M.Num)
    (H:Point M k u v x y z p j a b):
    M.le (block M k u v x y z p).src a ∧
      M.le a (M.add (block M k u v x y z p).src (block M k u v x y z p).len) := by
  obtain ⟨hj,t,ht,ha,hb⟩:=H
  rw [←ha]
  exact ⟨A.B8 _ _,add_le_add_left A HV ss _ _ _ ht⟩

theorem point_target (k u v x y z:M.Num)(p:Piece)(j a b:M.Num)
    (H:Point M k u v x y z p j a b):
    M.le (M.add (block M k u v x y z p).out (M.mul j (block M k u v x y z p).len)) b ∧
      M.le b (M.add (M.add (block M k u v x y z p).out (M.mul j (block M k u v x y z p).len)) (block M k u v x y z p).len) := by
  obtain ⟨hj,t,ht,ha,hb⟩:=H
  rw [←hb]
  exact ⟨A.B8 _ _,add_le_add_left A HV ss _ _ _ ht⟩

theorem same_piece_span (k u v x y z:M.Num)(p:Piece)(j i h i' h':M.Num)
    (H:SpanMap M k u v x y z p p j j i h i' h')
    (hh:strict M i h):strict M i' h' :=
  (rebase_strict_iff A HV ss _ _ _ _ _ _
    (point_rebase A HV ss k u v x y z p j i i' H.1)
    (point_rebase A HV ss k u v x y z p j h h' H.2)).mp hh

theorem same_piece_terminal (m k u v x y z:M.Num)(p:Piece)(j i h i' h':M.Num)
    (F W:M.Str)(RepeatH:Repeat M m k u v x y z F W)
    (H:SpanMap M k u v x y z p p j j i h i' h')
    (hs:h=suc M i):
    h'=suc M i' ∧ (M.bit i' W↔M.bit i F) :=by
  constructor
  · exact rebase_adjacent A HV ss _ _ _ _ _
      (point_rebase A HV ss k u v x y z p j i i' H.1)
      (hs ▸ point_rebase A HV ss k u v x y z p j h h' H.2)
  · have hi:strict M i (M.add (block M k u v x y z p).src (block M k u v x y z p).len):=
      strict_le_trans A HV ss _ _ _ (hs.symm ▸ (A.B11 _ _).mp (le_refl A i))
        (point_source A HV ss k u v x y z p j h h' H.2).2
    exact rebase_block_bit A HV ss m k u v x y z i i' j F W RepeatH _
      (block_mem A HV ss k u v x y z p) H.1.1 (point_rebase A HV ss k u v x y z p j i i' H.1) hi

#print axioms point_create
#print axioms point_unique
#print axioms point_source
#print axioms point_target
#print axioms same_piece_span
#print axioms same_piece_terminal
end ATG.PaperIPumpingInterval1076
