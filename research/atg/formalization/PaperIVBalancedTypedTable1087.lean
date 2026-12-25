import PaperIVBalancedOriginalLOC1085
import PaperIVBalancedGateNormalize1083
import PaperIVBalancedDecode1081

/-! Actual finite one-hot table serialization into the standard
canonical finite-set strings. All row/coordinate bits are explicit
polynomial-size lists; canonical trimming preserves their semantics. -/
namespace ATG.PaperIVBalanced1087
open ATG.TwoSorted FullFormula ATG.StandardV0 ATG.CanonicalStrings ATG.NonstandardStrings
open PaperIVBalanced1079 PaperIVBalanced1080 PaperIVBalanced1083 PaperIVBalanced1085
open ATGPaperIIIV0Arith
open SparsePLSPoint

def tableData (r m:Nat) (f:Nat→Nat) : List Bool :=
  List.ofFn (fun i:Fin (m*(r+1))=>f (i.val/(r+1)) == i.val%(r+1))
def tableWord (r m:Nat) (f:Nat→Nat) : stdCanonical.Str := canonWord (tableData r m f)
def tagData (m:Nat) (f:Nat→Bool) : List Bool := List.ofFn (fun i:Fin m=>f i.val)
def tagWord (m:Nat) (f:Nat→Bool) : stdCanonical.Str := canonWord (tagData m f)

theorem table_address_bound (r m k a:Nat) (hk:k<m) (ha:a≤r) :
    k*(r+1)+a<m*(r+1) := by
  have hh:=Nat.mul_le_mul_right (r+1) (show k+1≤m by omega)
  rw [Nat.add_mul,one_mul] at hh
  omega

theorem table_divmod (r k a:Nat) (ha:a≤r) :
    (k*(r+1)+a)/(r+1)=k ∧ (k*(r+1)+a)%(r+1)=a := by
  rw [Nat.mul_comm k (r+1),Nat.add_comm]
  constructor
  · rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt (by omega),Nat.zero_add]
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

theorem table_word_exact (r m:Nat) (f:Nat→Nat) (k a:Nat) (hk:k<m) (ha:a≤r) :
    tableM stdCanonical r k a (tableWord r m f) ↔ a=f k := by
  have hbound:=table_address_bound r m k a hk ha
  obtain ⟨hd,hm⟩:=table_divmod r k a ha
  change rawBit (k*(r+1)+a) (trim (tableData r m f)) ↔ _
  rw [trim_bit]
  unfold rawBit tableData
  rw [List.getElem?_ofFn,dif_pos hbound]
  simp only [Option.getD_some,hd,hm,beq_iff_eq]
  exact eq_comm

theorem tag_word_exact (m:Nat) (f:Nat→Bool) (k:Nat) (hk:k<m) :
    stdCanonical.bit k (tagWord m f) ↔ f k=true := by
  change rawBit k (trim (tagData m f)) ↔ _
  rw [trim_bit]
  unfold rawBit tagData
  rw [List.getElem?_ofFn,dif_pos hk]
  rfl

theorem table_word_length (r m:Nat) (f:Nat→Nat) :
    (tableWord r m f).val.length≤m*(r+1) := by
  change (trim (tableData r m f)).length≤_
  exact Nat.le_trans (trim_length _) (by simp [tableData])

theorem tag_word_length (m:Nat) (f:Nat→Bool) : (tagWord m f).val.length≤m := by
  change (trim (tagData m f)).length≤_
  exact Nat.le_trans (trim_length _) (by simp [tagData])

def rowAt (rows:List (BinaryRow Nat)) (k:Nat) : BinaryRow Nat := rows.getD k ⟨0,0,0,false⟩
def rowOperand (rows:List (BinaryRow Nat)) (j k:Nat) : Nat :=
  if j=0 then (rowAt rows k).a else if j=1 then (rowAt rows k).b else (rowAt rows k).c
def descriptor (r:Nat) (rows:List (BinaryRow Nat)) : SEnv stdCanonical :=
  fun j=>if j<3 then tableWord r rows.length (rowOperand rows j)
    else tagWord rows.length (fun k=>(rowAt rows k).isAnd)

def RowsBounded (r:Nat) (rows:List (BinaryRow Nat)) : Prop :=
  ∀ q∈rows,q.a≤r ∧ q.b≤r ∧ q.c≤r

theorem rowAt_mem (rows:List (BinaryRow Nat)) (k:Nat) (hk:k<rows.length) :
    rowAt rows k∈rows := by
  unfold rowAt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hk]
  simpa using List.getElem_mem hk

theorem descriptor_triple (r:Nat) (rows:List (BinaryRow Nat)) (k a b c:Nat)
    (hk:k<rows.length) (ha:a≤r) (hb:b≤r) (hc:c≤r) :
    Triple stdCanonical r k a b c (descriptor r rows) ↔
      a=(rowAt rows k).a ∧ b=(rowAt rows k).b ∧ c=(rowAt rows k).c := by
  unfold Triple descriptor
  simp only [show (0:Nat)<3 by decide,show (1:Nat)<3 by decide,show (2:Nat)<3 by decide,if_true]
  rw [table_word_exact r rows.length _ k a hk ha,
      table_word_exact r rows.length _ k b hk hb,table_word_exact r rows.length _ k c hk hc]
  simp [rowOperand]

theorem descriptor_tag (r:Nat) (rows:List (BinaryRow Nat)) (k:Nat) (hk:k<rows.length) :
    stdCanonical.bit k (descriptor r rows 3)↔(rowAt rows k).isAnd=true := by
  exact tag_word_exact rows.length _ k hk

theorem descriptor_WF (r:Nat) (rows:List (BinaryRow Nat)) (h:RowsBounded r rows) :
    GateWF stdCanonical r rows.length (descriptor r rows) := by
  intro k hk
  have hk':Nat.lt k rows.length:=Nat.lt_of_le_of_ne hk.1 hk.2
  let q:=rowAt rows k
  obtain ⟨ha,hb,hc⟩:=h q (rowAt_mem rows k hk')
  exact ⟨q.a,q.b,q.c,ha,hb,hc,(descriptor_triple r rows k q.a q.b q.c hk' ha hb hc).mpr ⟨rfl,rfl,rfl⟩,
    fun a b c ha' hb' hc' ht=>(descriptor_triple r rows k a b c hk' ha' hb' hc').mp ht⟩

def readNat (W:stdCanonical.Str) (i:Nat) : Bool := W.val.getD i false

theorem readNat_bit (W:stdCanonical.Str) (i:Nat) : stdCanonical.bit i W ↔ readNat W i=true := Iff.rfl

theorem gate_row_exact (r:Nat) (rows:List (BinaryRow Nat)) (k:Nat) (hk:k<rows.length) (W:stdCanonical.Str) :
    GateSem stdCanonical k (rowAt rows k).a (rowAt rows k).b (rowAt rows k).c (descriptor r rows) W ↔
      (rowAt rows k).accepts (readNat W) := by
  classical
  unfold GateSem BinaryRow.accepts
  have he:=descriptor_tag r rows k hk
  by_cases ht:(rowAt rows k).isAnd=true
  · have htag:=he.mpr ht
    rw [if_pos htag,if_pos ht]
    rw [readNat_bit,readNat_bit,readNat_bit]
    cases hA:readNat W (rowAt rows k).a <;> cases hB:readNat W (rowAt rows k).b <;>
      cases hC:readNat W (rowAt rows k).c <;> simp [mulF,hA,hB,hC]
  · have htag:¬stdCanonical.bit k (descriptor r rows 3):=fun hh=>ht (he.mp hh)
    rw [if_neg htag,if_neg ht]
    rw [readNat_bit,readNat_bit,readNat_bit]
    cases hA:readNat W (rowAt rows k).a <;> cases hB:readNat W (rowAt rows k).b <;>
      cases hC:readNat W (rowAt rows k).c <;> simp [addF,Xor,hA,hB,hC]

theorem descriptor_witness (r:Nat) (rows:List (BinaryRow Nat)) (h:RowsBounded r rows) (W:stdCanonical.Str) :
    GateWitness stdCanonical r rows.length (descriptor r rows) W ↔
      VLayout stdCanonical r W ∧ ∀ q∈rows,q.accepts (readNat W) := by
  constructor
  · rintro ⟨hl,hg⟩
    refine ⟨hl,?_⟩
    intro q hq
    obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hq
    have hqa:rowAt rows i=q:=by unfold rowAt; rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact he
    obtain ⟨ha,hb,hc⟩:=h q hq
    rw [←hqa] at ha hb hc ⊢
    exact (gate_row_exact r rows i hi W).mp
      (hg i ⟨Nat.le_of_lt hi,Nat.ne_of_lt hi⟩ _ _ _ ha hb hc
        ((descriptor_triple r rows i _ _ _ hi ha hb hc).mpr ⟨rfl,rfl,rfl⟩))
  · rintro ⟨hl,hg⟩
    refine ⟨hl,?_⟩
    intro k hk a b c ha hb hc ht
    have hk':Nat.lt k rows.length:=Nat.lt_of_le_of_ne hk.1 hk.2
    obtain ⟨rfl,rfl,rfl⟩:=(descriptor_triple r rows k a b c hk' ha hb hc).mp ht
    exact (gate_row_exact r rows k hk' W).mpr (hg _ (rowAt_mem rows k hk'))

end ATG.PaperIVBalanced1087
