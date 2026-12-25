import PaperIPumpingRepeatSelector1075

/-! Disjoint literal repeated-block address arithmetic valid inside bare V0.
The source indexing of a pumped word is unique even for zero-length
segments and repetition count zero. -/
namespace ATG.PaperIPumpingRepeatBlocks1075
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith
open ATGPaperIIIV0MoreArith ATGPaperIIIBitGuardModel ATGPaperIIICNBarePow
open ATG.PaperIPumpingRepeatSelector1075 ATG.PaperIPumpingLiteral1072
set_option maxHeartbeats 1500000

structure Block (M:Model) where
  out : M.Num
  src : M.Num
  len : M.Num
  copies : M.Num

def endAt (M:Model) (b:Block M):M.Num := M.add b.out (M.mul b.copies b.len)
def At (M:Model)(b:Block M)(p i:M.Num):Prop :=
  ∃ j,strict M j b.copies ∧ ∃ t,strict M t b.len ∧
    p=M.add (M.add b.out (M.mul j b.len)) t ∧ i=M.add b.src t

variable {M:Model}(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include A HV ss

theorem block_end_le (b:Block M):M.le b.out (endAt M b) := A.B8 _ _

theorem at_lower (b:Block M)(p i:M.Num)(h:At M b p i):M.le b.out p := by
  obtain ⟨j,hj,t,ht,he,_⟩:=h
  rw [he]
  exact le_trans A HV ss _ _ _ (A.B8 _ _) (A.B8 _ _)

theorem at_upper (b:Block M)(p i:M.Num)(h:At M b p i):strict M p (endAt M b) := by
  obtain ⟨j,hj,t,ht,he,_⟩:=h
  have hrect:=rect_inside_general A HV ss j j t b.len (le_refl A _) ht
  have hs:=mul_mono A HV ss (suc M j) b.copies b.len (suc_le_of_strict A _ _ hj)
  have hlt:=strict_le_trans A HV ss _ _ _ hrect hs
  rw [he,endAt,add_assoc A HV ss]
  have hh:=add_strict_left A HV ss _ _ b.out hlt
  exact hh

theorem at_unique (b:Block M)(p i i':M.Num)(h:At M b p i)(h':At M b p i'):i=i' := by
  obtain ⟨j,hj,t,ht,he,hi⟩:=h
  obtain ⟨j',hj',t',ht',he',hi'⟩:=h'
  have hsum:=he.symm.trans he'
  rw [add_assoc A HV ss,add_assoc A HV ss] at hsum
  have hsub:=add_cancel_left A HV ss _ _ _ hsum
  obtain ⟨_,ht⟩:=rect_unique_general A HV ss j j' t t' b.len ht ht' hsub
  rw [hi,hi',ht]

theorem at_disjoint (b c:Block M)(p i i':M.Num)
    (hbc:M.le (endAt M b) c.out)(h:At M b p i)(h':At M c p i'):False := by
  have hlt:=at_upper A HV ss b p i h
  have hle:=le_trans A HV ss _ _ _ hbc (at_lower A HV ss c p i' h')
  exact hlt.2 (A.B7 _ _ hlt.1 hle)

theorem at_list_unique (bs:List (Block M))
    (horder:bs.Pairwise (fun a b=>M.le (endAt M a) b.out))
    (p i i':M.Num)(h:∃ b∈bs,At M b p i)(h':∃ b∈bs,At M b p i'):i=i' := by
  induction bs with
  | nil=>simp at h
  | cons b bs ih=>
    obtain ⟨c,hc,hA⟩:=h
    obtain ⟨d,hd,hB⟩:=h'
    obtain ⟨hhead,htail⟩:=List.pairwise_cons.mp horder
    rcases List.mem_cons.mp hc with hc|hc
    · subst c
      rcases List.mem_cons.mp hd with hd|hd
      · subst d;exact at_unique A HV ss _ p i i' hA hB
      · exact False.elim (at_disjoint A HV ss _ d p i i' (hhead d hd) hA hB)
    · rcases List.mem_cons.mp hd with hd|hd
      · subst d;exact False.elim (at_disjoint A HV ss _ c p i' i (hhead c hc) hB hA)
      · exact ih htail ⟨c,hc,hA⟩ ⟨d,hd,hB⟩
  
theorem at_single (out src len p i:M.Num):
    At M ⟨out,src,len,M.one⟩ p i ↔
    ∃ t, strict M t len ∧ p=M.add out t ∧ i=M.add src t := by
  constructor
  · rintro ⟨j,hj,t,ht,he,hi⟩
    have h1:suc M M.zero=M.one:=zero_add A HV ss _
    have hj0 : j=M.zero := by
      by_contra hn
      exact hj.2 (A.B7 _ _ hj.1 (one_le_positive A HV ss _ ⟨A.B9 _,Ne.symm hn⟩))
    subst j
    rw [zero_mul A HV ss,A.B3] at he
    exact ⟨t,ht,he,hi⟩
  · rintro ⟨t,ht,he,hi⟩
    exact ⟨M.zero,one_positive A HV ss,t,ht,by rw [zero_mul A HV ss,A.B3,he],hi⟩

def blocks (M:Model)(k u v x y z:M.Num):List (Block M) :=
  let first:=M.add u v
  let middle:=M.add first x
  let last:=M.add middle y
  let firstK:=M.add u (M.mul k v)
  let middleK:=M.add firstK x
  let lastK:=M.add middleK (M.mul k y)
  [⟨M.zero,M.zero,u,M.one⟩,⟨u,u,v,k⟩,⟨firstK,first,x,M.one⟩,
    ⟨middleK,middle,y,k⟩,⟨lastK,last,z,M.one⟩]

def Mapped (M:Model)(k u v x y z p i:M.Num):Prop :=
  ∃ b∈blocks M k u v x y z,At M b p i

theorem blocks_ordered (k u v x y z:M.Num) :
    (blocks M k u v x y z).Pairwise (fun a b=>M.le (endAt M a) b.out) := by
  let uK:=M.add u (M.mul k v)
  let xK:=M.add uK x
  let yK:=M.add xK (M.mul k y)
  have hu:M.le u uK:=A.B8 _ _
  have hx:M.le uK xK:=A.B8 _ _
  have hy:M.le xK yK:=A.B8 _ _
  simp [blocks,endAt,one_mul A HV ss,zero_add A HV ss,le_refl A]
  exact ⟨⟨hu,le_trans A HV ss _ _ _ hu hx,le_trans A HV ss _ _ _ hu (le_trans A HV ss _ _ _ hx hy)⟩,
    ⟨hx,le_trans A HV ss _ _ _ hx hy⟩,hy⟩

theorem mapped_unique (k u v x y z p i i':M.Num)
    (h:Mapped M k u v x y z p i)(h':Mapped M k u v x y z p i'):i=i' :=
  at_list_unique A HV ss _ (blocks_ordered A HV ss k u v x y z) p i i' h h'

#print axioms at_lower
#print axioms at_upper
#print axioms at_unique
#print axioms at_disjoint
#print axioms at_list_unique
#print axioms at_single
#print axioms blocks_ordered
#print axioms mapped_unique
end ATG.PaperIPumpingRepeatBlocks1075
