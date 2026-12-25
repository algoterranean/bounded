import PaperIIIFlowStdPack1073
import PaperIIIGraphFlowResidual
import Mathlib.Logic.Equiv.Fin.Basic

namespace PaperIII.GraphCert.FlowStd
open ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.TwoSorted ATGPaperIIIV0Arith PaperI.RelDFA
open scoped BigOperators
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
set_option maxHeartbeats 1500000

theorem pcnt_fin (m:Nat)(P:Nat → Prop)(Q:Fin m → Prop)(h:∀ j:Fin m,P j.val↔Q j):
    pcnt P m=(Finset.univ.filter Q).card:=by
  unfold pcnt
  rw [←Fin.sum_univ_eq_sum_range]
  calc
    _=∑ j:Fin m, if Q j then 1 else 0:=by
      apply Finset.sum_congr rfl
      intro j _
      rw [h j]
    _=_ := by simp [←Finset.sum_filter]

def relOf (m:Nat)(A:stdCanonical.Str):Rel m:=fun u v=>row stdCanonical m u.val v.val A

theorem outgoing_count {m:Nat}(A:stdCanonical.Str)(u:Fin m):
    pcnt (fun j=>edgeBit stdCanonical m u.val j A false) m=out (relOf m A) u:=
  pcnt_fin _ _ _ (fun j=>Iff.rfl)
theorem incoming_count {m:Nat}(A:stdCanonical.Str)(u:Fin m):
    pcnt (fun j=>edgeBit stdCanonical m u.val j A true) m=inc (relOf m A) u:=
  pcnt_fin _ _ _ (fun j=>Iff.rfl)

theorem count_packed_out {m:Nat}(F:Rel m)(u:Fin m):
    pcnt (fun j=>edgeBit stdCanonical m u.val j (packRel F) false) m=out F u:=
  pcnt_fin _ _ _ (fun j=>packed_rel_exact F u j)
theorem count_packed_in {m:Nat}(F:Rel m)(u:Fin m):
    pcnt (fun j=>edgeBit stdCanonical m u.val j (packRel F) true) m=inc F u:=
  pcnt_fin _ _ _ (fun j=>packed_rel_exact F j u)

theorem flow_pack {m:Nat}(E:stdCanonical.Str)(s t:Fin m)(F:Rel m)(v:Nat)
    (hf:Feasible (relOf m E) s t F v):
    ∃ A O I,FlowValid stdCanonical m s.val t.val v E A O I:=by
  let A:=packRel F
  have hm:0 < m:=by have h:=s.isLt;omega
  obtain ⟨O,hO,hOR⟩:=countTable_pack m hm A false
  obtain ⟨I,hI,hIR⟩:=countTable_pack m hm A true
  have hv:v ≤ m:=feasible_bound _ _ _ _ _ hf
  refine ⟨A,O,I,⟨pack_len _ _,?_,hO,hI,hv,?_,?_,?_⟩⟩
  · intro u j hu hj hA
    let U:Fin m:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
    let J:Fin m:=⟨j,Nat.lt_of_le_of_ne hj.1 hj.2⟩
    exact hf.1 U J ((packed_rel_exact F U J).mp hA)
  · exact (hOR _ _ _ s.isLt (Nat.le_refl _) (by omega)).mpr (hf.2.1.symm.trans (count_packed_out F s).symm)
  · exact (hIR _ _ _ t.isLt (Nat.le_refl _) (by omega)).mpr (hf.2.2.1.symm.trans (count_packed_in F t).symm)
  · intro u a b hu hs ht ha hb hA hB
    change Nat at u a b
    change a ≤ m at ha
    change b ≤ m at hb
    let U:Fin m:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
    have eA: a=out F U:=(hOR _ _ _ U.isLt (Nat.le_refl _) (by omega)).mp hA |>.trans (count_packed_out F U)
    have eB: b=inc F U:=(hIR _ _ _ U.isLt (Nat.le_refl _) (by omega)).mp hB |>.trans (count_packed_in F U)
    rw [eA,eB]
    exact hf.2.2.2 U (fun h=>hs (congrArg Fin.val h)) (fun h=>ht (congrArg Fin.val h))

theorem countTable_exact_given {m:Nat}(A Y:stdCanonical.Str)(incoming:Bool)
    (H:CountTable stdCanonical m A Y incoming)(u:Fin m):
    ∀ i ≤ m,∀ a ≤ m,countBit stdCanonical m u.val i a Y → a=pcnt (fun j=>edgeBit stdCanonical m u.val j A incoming) i:=by
  let P:=fun j=>edgeBit stdCanonical m u.val j A incoming
  obtain ⟨h0,hOne,hBound,hStep⟩:=H.2 u.val ⟨u.isLt.le,u.isLt.ne⟩
  intro i hi
  induction i with
  | zero=>
    intro a ha hA
    have h:=oneHot_equal (hOne _ (Nat.zero_le _)) ⟨(show a ≤ m+1 by omega),by change a ≠ m+1;omega⟩
      ⟨Nat.zero_le _,by change 0 ≠ m+1;omega⟩ hA h0
    simpa [pcnt] using h
  | succ i ih=>
    intro a ha hA
    have hi':i < m:=by omega
    obtain ⟨b,hb,hB,_⟩:=hOne i hi'.le
    change Nat at b
    have hb':b ≤ m:=Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hb.1 hb.2)
    have he:=ih hi'.le b hb' hB
    have h:=hStep i b a ⟨hi'.le,hi'.ne⟩ hb
      ⟨by change a ≤ m+1;omega,by change a ≠ m+1;omega⟩ hB hA
    change (P i → a=b+1)∧(¬P i → a=b) at h
    rw [prefix_step,←he]
    by_cases hh:P i
    · change edgeBit stdCanonical m u.val i A incoming at hh
      simpa [hh] using h.1 hh
    · change ¬edgeBit stdCanonical m u.val i A incoming at hh
      simpa [hh] using h.2 hh

theorem flow_unpack {m:Nat}(E A O I:stdCanonical.Str)(s t:Fin m)(v:Nat)
    (H:FlowValid stdCanonical m s.val t.val v E A O I):
    Feasible (relOf m E) s t (relOf m A) v:=by
  have hv:=H.2.2.2.2.1
  have hO:=H.2.2.1
  have hI:=H.2.2.2.1
  have hSO:=countTable_exact_given A O false hO s m (Nat.le_refl _) v hv H.2.2.2.2.2.1
  have hTI:=countTable_exact_given A I true hI t m (Nat.le_refl _) v hv H.2.2.2.2.2.2.1
  refine ⟨fun u w h=>H.2.1 _ _ ⟨u.isLt.le,u.isLt.ne⟩ ⟨w.isLt.le,w.isLt.ne⟩ h,
    (hSO.trans (outgoing_count A s)).symm,(hTI.trans (incoming_count A t)).symm,?_⟩
  intro u hs ht
  obtain ⟨a,ha,hA,_⟩:=(hO.2 u.val ⟨u.isLt.le,u.isLt.ne⟩).2.1 m (Nat.le_refl _)
  obtain ⟨b,hb,hB,_⟩:=(hI.2 u.val ⟨u.isLt.le,u.isLt.ne⟩).2.1 m (Nat.le_refl _)
  change Nat at a b
  have ha':a ≤ m:=Nat.le_of_lt_succ (Nat.lt_of_le_of_ne ha.1 ha.2)
  have hb':b ≤ m:=Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hb.1 hb.2)
  have e:=H.2.2.2.2.2.2.2 u.val a b ⟨u.isLt.le,u.isLt.ne⟩
    (fun h=>hs (Fin.ext h)) (fun h=>ht (Fin.ext h)) ha' hb' hA hB
  have eA:=countTable_exact_given A O false hO u m (Nat.le_refl _) a ha' hA
  have eB:=countTable_exact_given A I true hI u m (Nat.le_refl _) b hb' hB
  exact (eA.trans (outgoing_count A u)).symm.trans (e.trans (eB.trans (incoming_count A u)))

theorem packed_capacity {m:Nat}(E:Rel m)(C:Fin m → Prop):
    pcnt (fun j=>stdCanonical.bit j (packRel (fun u v=>C u∧¬C v∧E u v))) (m*m)=capacity E C:=by
  unfold pcnt capacity
  rw [←Fin.sum_univ_eq_sum_range,←Fintype.sum_prod_type']
  apply Fintype.sum_equiv (@finProdFinEquiv m m).symm
  intro j
  let p:=(@finProdFinEquiv m m).symm j
  have he:j.val=p.1.val*m+p.2.val:=by
    have h:=congrArg Fin.val ((@finProdFinEquiv m m).apply_symm_apply j)
    change p.2.val+m*p.1.val=j.val at h
    rw [Nat.mul_comm m p.1.val] at h
    omega
  rw [he]
  change (if row stdCanonical m p.1.val p.2.val (packRel (fun u v=>C u∧¬C v∧E u v)) then 1 else 0)=_
  rw [packed_rel_exact]
  dsimp [p]
  split <;> simp_all

theorem cut_pack {m:Nat}(E:stdCanonical.Str)(s t:Fin m)(C:Fin m → Prop)(v:Nat)
    (hs:C s)(ht:¬C t)(hc:capacity (relOf m E) C=v):
    ∃ D X Y,CutValid stdCanonical m s.val t.val v E D X Y:=by
  let D:=pack m (fun j=>∃ h:j < m,C ⟨j,h⟩)
  let X:=packRel (fun u w=>C u∧¬C w∧relOf m E u w)
  have hD (u:Fin m):stdCanonical.bit u.val D↔C u:=by
    change stdCanonical.bit u.val (pack m (fun j=>∃ h:j < m,C ⟨j,h⟩))↔C u
    rw [pack_bit _ _ _ u.isLt]
    exact ⟨fun ⟨_,h⟩=>h,fun h=>⟨u.isLt,h⟩⟩
  obtain ⟨Y,hY,hYR⟩:=dense_count_pack (m*m) X
  have ev:pcnt (fun j=>stdCanonical.bit j X) (m*m)=v:=(packed_capacity _ _).trans hc
  refine ⟨D,X,Y,⟨pack_len _ _,(hD s).mpr hs,fun h=>ht ((hD t).mp h),pack_len _ _,?_,hY,?_⟩⟩
  · intro u w hu hw
    let U:Fin m:=⟨u,Nat.lt_of_le_of_ne hu.1 hu.2⟩
    let W:Fin m:=⟨w,Nat.lt_of_le_of_ne hw.1 hw.2⟩
    change row stdCanonical m U.val W.val X↔relOf m E U W∧stdCanonical.bit U.val D∧¬stdCanonical.bit W.val D
    change row stdCanonical m U.val W.val (packRel (fun u w=>C u∧¬C w∧relOf m E u w))↔_
    rw [packed_rel_exact,hD,hD]
    tauto
  · have hv:v < m*m+1:=by have h:=prefix_bound (fun j=>stdCanonical.bit j X) (m*m);omega
    exact ⟨⟨hv.le,hv.ne⟩,(hYR _ _ (Nat.le_refl _) hv).mpr ev.symm⟩

#print axioms pcnt_fin
#print axioms outgoing_count
#print axioms incoming_count
#print axioms count_packed_out
#print axioms count_packed_in
#print axioms flow_pack
#print axioms countTable_exact_given
#print axioms flow_unpack
#print axioms packed_capacity
#print axioms cut_pack
end
end PaperIII.GraphCert.FlowStd
