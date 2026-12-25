import PaperIIIFlowStdCut1073
import PaperIIIGraphFlowValid

namespace PaperIII.GraphCert.FlowStd
open ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.TwoSorted ATGPaperIIIV0Arith PaperI.RelDFA
open scoped BigOperators
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
set_option maxHeartbeats 1500000

def pack (n:Nat)(P:Nat → Prop):stdCanonical.Str:=
  ⟨trim ((List.range n).map (fun i=>decide (P i))),trim_canon _⟩
theorem pack_len (n:Nat)(P:Nat → Prop):stdCanonical.le (stdCanonical.length (pack n P)) n := by
  change (trim ((List.range n).map (fun i=>decide (P i)))).length ≤ n
  exact (trim_length _).trans (by simp)
theorem pack_bit (n:Nat)(P:Nat → Prop)(i:Nat)(hi:i < n):
    stdCanonical.bit i (pack n P)↔P i := by
  change rawBit i (trim _)↔_
  rw [trim_bit]
  unfold rawBit
  simp [List.getElem?_map,List.getElem?_range hi]

def lifted {m:Nat}(R:Rel m)(u v:Nat):Prop:=
  ∃ (hu:u < m)(hv:v < m), R ⟨u,hu⟩ ⟨v,hv⟩
def packRel {m:Nat}(R:Rel m):stdCanonical.Str:=pack (m*m) (fun j=>lifted R (j/m) (j%m))

theorem rectBound {m u v:Nat}(hu:u < m)(hv:v < m):u*m+v < m*m := by
  have h:=Nat.mul_le_mul_right m (show u+1 ≤ m by omega)
  rw [Nat.add_mul,Nat.one_mul] at h
  omega
theorem rectDiv {m u v:Nat}(hv:v < m):(u*m+v)/m=u := by
  rw [Nat.mul_comm u m,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hv,Nat.add_zero]
theorem rectMod {m u v:Nat}(hv:v < m):(u*m+v)%m=v := by
  rw [Nat.mul_comm u m,Nat.mul_add_mod,Nat.mod_eq_of_lt hv]

theorem packed_rel_exact {m:Nat}(R:Rel m)(u v:Fin m):
    row stdCanonical m u.val v.val (packRel R)↔R u v := by
  change stdCanonical.bit (u.val*m+v.val) (packRel R)↔_
  rw [packRel,pack_bit _ _ _ (rectBound u.isLt v.isLt),rectDiv v.isLt,rectMod v.isLt]
  exact ⟨fun ⟨_,_,h⟩=>h,fun h=>⟨u.isLt,v.isLt,h⟩⟩

def pcnt (P:Nat → Prop)(i:Nat):Nat:=∑ j ∈ Finset.range i,if P j then 1 else 0
theorem prefix_bound (P:Nat → Prop)(i:Nat):pcnt P i ≤ i := by
  induction i with
  | zero=>simp [pcnt]
  | succ i ih=>
    rw [pcnt,Finset.sum_range_succ]
    change pcnt P i+_ ≤ i+1
    split <;> omega

theorem prefix_step (P:Nat → Prop)(i:Nat):pcnt P (i+1)=pcnt P i+(if P i then 1 else 0):=
  Finset.sum_range_succ _ _

theorem prefix_congr (P Q:Nat → Prop)(i:Nat)(h:∀ j < i,P j↔Q j):pcnt P i=pcnt Q i := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j (Finset.mem_range.mp hj)]

theorem dense_count_pack (h:Nat)(X:stdCanonical.Str):
    ∃ Y:stdCanonical.Str,CountRows stdCanonical h X Y∧
      ∀ i a:Nat,i ≤ h → a < h+1 → (row stdCanonical (h+1) i a Y↔a=pcnt (fun j=>stdCanonical.bit j X) i) := by
  let P:=fun j=>stdCanonical.bit j X
  obtain ⟨Y,hLen,hY⟩:=std_row_pack (h+1) h (pcnt P) (fun i hi=>Nat.lt_succ_of_le ((prefix_bound P i).trans hi))
  refine ⟨Y,⟨hLen,?_,?_,?_,?_⟩,hY⟩
  · exact (hY 0 0 (by omega) (by omega)).mpr (by simp [pcnt])
  · intro i hi
    change Nat at i
    change i≤h at hi
    have ha:pcnt P i < h+1 := by have hh:=prefix_bound P i; omega
    exact ⟨pcnt P i,⟨ha.le,ha.ne⟩,(hY _ _ hi ha).mpr rfl,
      fun a ha hA=>(hY _ _ hi (Nat.lt_of_le_of_ne ha.1 ha.2)).mp hA⟩
  · intro i a hi ha hA
    change Nat at i a
    rw [(hY _ _ hi (Nat.lt_of_le_of_ne ha.1 ha.2)).mp hA]
    exact prefix_bound P i
  · intro i a b hi ha hb hA hB
    change Nat at i a b
    have hi':i < h:=Nat.lt_of_le_of_ne hi.1 hi.2
    rw [show suc stdCanonical i=i+1 from rfl] at hB
    change (stdCanonical.bit i X→b=a+1)∧(¬stdCanonical.bit i X→b=a)
    rw [(hY _ _ hi'.le (Nat.lt_of_le_of_ne ha.1 ha.2)).mp hA,
      (hY _ _ (by omega) (Nat.lt_of_le_of_ne hb.1 hb.2)).mp hB,prefix_step]
    exact ⟨fun h=>by simp [P,h],fun h=>by simp [P,h]⟩

theorem countTable_pack (m:Nat)(hm:0 < m)(A:stdCanonical.Str)(incoming:Bool):
    ∃ Y:stdCanonical.Str,CountTable stdCanonical m A Y incoming∧
      ∀ u i a:Nat,u < m → i ≤ m → a < m+1 → 
        (countBit stdCanonical m u i a Y↔a=pcnt (fun j=>edgeBit stdCanonical m u j A incoming) i) := by
  let c:=m+1
  let h:=m*c-1
  let v:=fun k=>pcnt (fun j=>edgeBit stdCanonical m (k/c) j A incoming) (k%c)
  have hv:∀ k ≤ h,v k < c:=fun k _=>lt_of_le_of_lt (prefix_bound _ _) (Nat.mod_lt _ (by omega))
  obtain ⟨Y,hLen,hY⟩:=std_row_pack c h v hv
  have hRow:∀ u i a:Nat,u < m → i ≤ m → a < m+1 → 
      (countBit stdCanonical m u i a Y↔a=pcnt (fun j=>edgeBit stdCanonical m u j A incoming) i) := by
    intro u i a hu hi ha
    have hB:u*c+i ≤ h := by
      have hR:=rectBound (m:=c) (u:=u) (v:=i) (by omega) (by omega)
      have hM:=Nat.mul_le_mul_right c (show u+1 ≤ m by omega)
      rw [Nat.add_mul,Nat.one_mul] at hM
      have hh:0 < m*c:=Nat.mul_pos hm (by omega)
      unfold h
      omega
    change row stdCanonical c (u*c+i) a Y↔_
    rw [hY _ _ hB ha]
    unfold v
    rw [rectDiv (m:=c) (by omega),rectMod (m:=c) (by omega)]
  refine ⟨Y,⟨?_,?_⟩,hRow⟩
  · change Y.val.length ≤ m*c*c
    have he:h+1=m*c := by unfold h;have hh:0 < m*c:=Nat.mul_pos hm (by omega);omega
    rw [←he]
    exact hLen
  · intro u hu
    change Nat at u
    have hu':u < m:=Nat.lt_of_le_of_ne hu.1 hu.2
    let P:=fun j=>edgeBit stdCanonical m u j A incoming
    refine ⟨(hRow u 0 0 hu' (by omega) (by omega)).mpr (by simp [pcnt]),?_,?_,?_⟩
    · intro i hi
      change Nat at i
      change i≤m at hi
      have ha:pcnt P i < m+1 := by have hh:=prefix_bound P i;omega
      exact ⟨pcnt P i,⟨ha.le,ha.ne⟩,(hRow _ _ _ hu' hi ha).mpr rfl,
        fun a ha hA=>(hRow _ _ _ hu' hi (Nat.lt_of_le_of_ne ha.1 ha.2)).mp hA⟩
    · intro i a hi ha hA
      change Nat at i a
      rw [(hRow _ _ _ hu' hi (Nat.lt_of_le_of_ne ha.1 ha.2)).mp hA]
      exact prefix_bound P i
    · intro i a b hi ha hb hA hB
      change Nat at i a b
      have hi':i < m:=Nat.lt_of_le_of_ne hi.1 hi.2
      rw [show suc stdCanonical i=i+1 from rfl] at hB
      change (edgeBit stdCanonical m u i A incoming→b=a+1)∧(¬edgeBit stdCanonical m u i A incoming→b=a)
      rw [(hRow _ _ _ hu' hi'.le (Nat.lt_of_le_of_ne ha.1 ha.2)).mp hA,
          (hRow _ _ _ hu' (by omega) (Nat.lt_of_le_of_ne hb.1 hb.2)).mp hB,prefix_step]
      exact ⟨fun h=>by simp [P,h],fun h=>by simp [P,h]⟩

#print axioms pack_len
#print axioms pack_bit
#print axioms rectBound
#print axioms rectDiv
#print axioms rectMod
#print axioms packed_rel_exact
#print axioms prefix_bound
#print axioms prefix_step
#print axioms prefix_congr
#print axioms dense_count_pack
#print axioms countTable_pack
end
end PaperIII.GraphCert.FlowStd
