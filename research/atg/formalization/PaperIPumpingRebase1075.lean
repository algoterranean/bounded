import PaperIPumpingContextShift1075

/-! Source-to-target interval relocation without subtraction. The
explicit additive offset works equally for expanding context copies
and the k=0 deletion case. Exact order, adjacency and terminal
bits are transported by the represented block mapping. -/
namespace ATG.PaperIPumpingRebase1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIBitGuardModel
open ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingRepeatBlocks1075

def Rebase (M:Model)(src dst a b:M.Num):Prop :=
  ∃ off,M.add src off=a∧M.add dst off=b

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem rebase_exists (src dst a:M.Num)(h:M.le src a):
    ∃ b,Rebase M src dst a b:=by
  obtain ⟨off,hoff⟩:=(le_difference A HV ss src a).mp h
  exact ⟨M.add dst off,off,hoff,rfl⟩

theorem rebase_unique (src dst a b c:M.Num)(h:Rebase M src dst a b)(h':Rebase M src dst a c):b=c:=by
  obtain ⟨i,hi,hb⟩:=h
  obtain ⟨j,hj,hc⟩:=h'
  have he:=add_cancel_left A HV ss src i j (hi.trans hj.symm)
  rw [←hb,←hc,he]

theorem rebase_injective (src dst a b c:M.Num)(h:Rebase M src dst a c)(h':Rebase M src dst b c):a=b:=by
  obtain ⟨i,hi,hb⟩:=h
  obtain ⟨j,hj,hc⟩:=h'
  have he:=add_cancel_left A HV ss dst i j (hb.trans hc.symm)
  rw [←hi,←hj,he]

theorem rebase_le_iff (src dst a b c d:M.Num)(h:Rebase M src dst a b)(h':Rebase M src dst c d):
    M.le a c↔M.le b d:=by
  obtain ⟨i,hi,hb⟩:=h
  obtain ⟨j,hj,hd⟩:=h'
  rw [←hi,←hj,←hb,←hd]
  exact ⟨fun h=>add_le_add_left A HV ss _ _ _ (le_cancel_add_left A HV ss _ _ _ h),
    fun h=>add_le_add_left A HV ss _ _ _ (le_cancel_add_left A HV ss _ _ _ h)⟩

theorem rebase_strict_iff (src dst a b c d:M.Num)(h:Rebase M src dst a b)(h':Rebase M src dst c d):
    strict M a c↔strict M b d:=by
  constructor
  · intro H
    exact ⟨(rebase_le_iff A HV ss _ _ _ _ _ _ h h').mp H.1,
      fun he=>H.2 (rebase_injective A HV ss _ _ _ _ _ h (he.symm ▸ h'))⟩
  · intro H
    exact ⟨(rebase_le_iff A HV ss _ _ _ _ _ _ h h').mpr H.1,
      fun he=>H.2 (rebase_unique A HV ss _ _ _ _ _ h (he.symm ▸ h'))⟩

theorem rebase_suc (src dst a b:M.Num)(h:Rebase M src dst a b):
    Rebase M src dst (suc M a) (suc M b):=by
  obtain ⟨off,ha,hb⟩:=h
  exact ⟨suc M off,by rw [A.B4,ha],by rw [A.B4,hb]⟩

theorem rebase_adjacent (src dst a b c:M.Num)(h:Rebase M src dst a b)
    (h':Rebase M src dst (suc M a) c):
    c=suc M b:=rebase_unique A HV ss _ _ _ _ _ h' (rebase_suc A HV ss _ _ _ _ h)

theorem rebase_end (src dst len:M.Num):Rebase M src dst (M.add src len) (M.add dst len):=
  ⟨len,rfl,rfl⟩

theorem rebase_offset_bound (src dst a b len:M.Num)(h:Rebase M src dst a b)
    (ha:strict M a (M.add src len)):
    ∃ t,strict M t len∧M.add src t=a∧M.add dst t=b:=by
  obtain ⟨t,ht,hb⟩:=h
  rw [←ht] at ha
  exact ⟨t,strict_cancel_add_left A HV ss _ _ _ ha,ht,hb⟩

theorem repeat_bit_of_mapped (m k u v x y z p i:M.Num)(F W:M.Str)
    (H:Repeat M m k u v x y z F W)(hm:Mapped M k u v x y z p i):
    M.bit p W↔M.bit i F:=by
  obtain ⟨b,hb,hAt⟩:=hm
  simp only [blocks,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl|rfl
  · obtain ⟨t,ht,he,hi⟩:=(at_single A HV ss _ _ _ _ _).mp hAt
    rw [zero_add A HV ss] at he hi
    rw [he,hi]
    exact H.2.1 t ht
  · obtain ⟨j,hj,t,ht,he,hi⟩:=hAt
    rw [he,hi]
    exact H.2.2.1 j hj t ht
  · obtain ⟨t,ht,he,hi⟩:=(at_single A HV ss _ _ _ _ _).mp hAt
    rw [he,hi]
    exact H.2.2.2.1 t ht
  · obtain ⟨j,hj,t,ht,he,hi⟩:=hAt
    rw [he,hi]
    exact H.2.2.2.2.1 j hj t ht
  · obtain ⟨t,ht,he,hi⟩:=(at_single A HV ss _ _ _ _ _).mp hAt
    rw [he,hi]
    exact H.2.2.2.2.2 t ht

theorem rebase_block_bit (m k u v x y z a b j:M.Num)(F W:M.Str)(H:Repeat M m k u v x y z F W)
    (blk:Block M)(hblk:blk∈blocks M k u v x y z)(hj:strict M j blk.copies)
    (hr:Rebase M blk.src (M.add blk.out (M.mul j blk.len)) a b)
    (ha:strict M a (M.add blk.src blk.len)):M.bit b W↔M.bit a F:=by
  obtain ⟨t,ht,hSrc,hDst⟩:=rebase_offset_bound A HV ss _ _ _ _ _ hr ha
  exact repeat_bit_of_mapped A HV ss _ _ _ _ _ _ _ b a F W H
    ⟨blk,hblk,j,hj,t,ht,hDst.symm,hSrc.symm⟩

#print axioms rebase_exists
#print axioms rebase_unique
#print axioms rebase_injective
#print axioms rebase_le_iff
#print axioms rebase_strict_iff
#print axioms rebase_suc
#print axioms rebase_adjacent
#print axioms rebase_end
#print axioms rebase_offset_bound
#print axioms repeat_bit_of_mapped
#print axioms rebase_block_bit
end ATG.PaperIPumpingRebase1075
