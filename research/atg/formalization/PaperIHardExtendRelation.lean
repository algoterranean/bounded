import PaperIHardExtendBits

namespace PaperI.HardNative
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open ATG.TwoSorted
noncomputable section
set_option maxHeartbeats 1500000

def hardNewState (q b n t : Nat) (E W : Bits) (i c : Nat) : Prop :=
  (i≤t∧hardStateRead q b n t W i c) ∨ (i=t+1∧hardNextRead q b n t E W c)

def hardNewInput (n i h : Nat) : Prop :=
  (i≤n∧h=i) ∨ (n ≤ i∧h=n)

def hardNewRowBit (q b n t : Nat) (E W : Bits) (i z : Nat) : Prop :=
  (z≤q+1∧hardNewState q b n t E W i z) ∨
  (∃ h≤n, z=q+2+h∧hardNewInput n i h) ∨
  z=q+2+(n+2) ∨ z=q+2+(n+2)+(t+2) ∨ z=q+2+(n+2)+6*(t+2)

def hardExtendBit (q b n t : Nat) (E W : Bits) (x : Nat) : Prop :=
  (x<(q+2)*b∧bitAt W x) ∨
  (∃ i≤t+1,∃ z<hardStride q n (t+1),x=hardBase q b n (t+1) i+z∧hardNewRowBit q b n t E W i z) ∨
  x=hardBase q b n (t+1) (t+2)

theorem hardNewRowBit_exact (L : Layout) (H : Fits L) (W : Bits) (t i z : Nat)
    (hc : checkPackedTrace .search (marked L) (mark (hardLongInput L.h)) t W=true)
    (hi:i≤t+1) :
    hardNewRowBit L.q (width L.q) (L.h+1) t (marked L) W i z ↔
    z=longState L (hardLongInput L.h) i ∨ z=L.q+2+min i (L.h+1) ∨
      z=L.q+2+(L.h+1+2) ∨ z=L.q+2+(L.h+1+2)+(t+2) ∨
      z=L.q+2+(L.h+1+2)+6*(t+2) := by
  let F:=hardLongInput L.h
  have hn : L.h<F.length := by simp [F,hardLongInput]
  have hlen:F.length=L.h+1 := by simp [F,hardLongInput]
  have hst : ∀ c≤L.q+1, hardNewState L.q (width L.q) (L.h+1) t (marked L) W i c↔c=longState L F i := by
    intro c hC
    unfold hardNewState
    by_cases h:i≤t
    · have Hbit : hardStateRead L.q (width L.q) (L.h+1) t W i c↔c=longState L F i := by
        unfold hardStateRead bitAt
        rw [hardBase_exact,←rowBaseN_exact,←hlen,supplied_packed_state L H F W t i c hc h hC,runAt_long_simple L H F hn]
        rfl
      rw [Hbit]
      simp [h,show i≠t+1 by omega]
    · have he:i=t+1 := by omega
      rw [he,hardNextRead_exact L H W t c hc hC]
      simp [F]
  unfold hardNewRowBit
  have hA : (z≤L.q+1∧hardNewState L.q (width L.q) (L.h+1) t (marked L) W i z) ↔
      z=longState L F i := by
    by_cases hz:z≤L.q+1
    · simp [hz,hst z hz]
    · have hb:=longState_bound L H F hn i
      constructor
      · exact fun h=>(hz h.1).elim
      · intro h;omega
  have hB : (∃ h≤L.h+1,z=L.q+2+h∧hardNewInput (L.h+1) i h) ↔
      z=L.q+2+min i (L.h+1) := by
    unfold hardNewInput
    by_cases h:i≤L.h+1
    · rw [min_eq_left h]
      constructor
      · rintro ⟨a,ha,hz,hh⟩;omega
      · intro he;exact ⟨i,h,he,Or.inl ⟨h,rfl⟩⟩
    · rw [min_eq_right (by omega)]
      constructor
      · rintro ⟨a,ha,hz,hh⟩;omega
      · intro he;exact ⟨L.h+1,le_rfl,he,Or.inr ⟨by omega,rfl⟩⟩
  rw [hA,hB]

theorem hardExtendBit_exact (L : Layout) (H : Fits L) (W V : Bits) (t x : Nat)
    (hc : checkPackedTrace .search (marked L) (mark (hardLongInput L.h)) t W=true)
    (hv : checkPackedTrace .search (marked L) (mark (hardLongInput L.h)) (t+1) V=true) :
    hardExtendBit L.q (width L.q) (L.h+1) t (marked L) W x↔bitAt V x := by
  let F:=hardLongInput L.h
  have hn : L.h<F.length := by simp [F,hardLongInput]
  have hlen:F.length=L.h+1 := by simp [F,hardLongInput]
  let R:=(L.q+2)*width L.q
  let B:=hardStride L.q (L.h+1) (t+1)
  have hB : B=(wireCodec .search L.q F.length (t+1)).size := by rw [hlen];exact hardStride_exact _ _ _
  have hBpos:0<B := by unfold B hardStride;omega
  have hsize : V.length=R+(t+2)*B+1 ∧ bitAt V (R+(t+2)*B) := by
    have h:=supplied_long_size L H F V (t+1) hv
    rw [←hB] at h
    exact h
  have hrow (i z : Nat) (hi:i≤t+1) (hz:z<B) :
      hardNewRowBit L.q (width L.q) (L.h+1) t (marked L) W i z ↔ bitAt V (R+i*B+z) := by
    rw [hardNewRowBit_exact L H W t i z hc hi]
    unfold bitAt
    have he:=supplied_long_row L H F V hn (t+1) i z hv hi (hB ▸ hz)
    rw [hlen] at he
    rw [←hardBase_exact] at he
    exact he.symm
  have hbound (i z : Nat) (hi:i≤t+1) (hz:z<B) : i*B+z<(t+2)*B := calc
    i*B+z < i*B+B := by omega
    _=(i+1)*B := by ring
    _≤(t+2)*B := Nat.mul_le_mul_right _ (by omega)
  change (x<R∧bitAt W x) ∨ (∃ i≤t+1,∃ z<B,x=R+i*B+z∧hardNewRowBit L.q (width L.q) (L.h+1) t (marked L) W i z) ∨ x=R+(t+2)*B ↔ _
  constructor
  · rintro (⟨hx,hw⟩|⟨i,hi,z,hz,rfl,hh⟩|rfl)
    · obtain ⟨RW,hRW,hOW⟩:=supplied_rank_decode L H F W t hc
      obtain ⟨RV,hRV,hOV⟩:=supplied_rank_decode L H F V (t+1) hv
      have hb:0<width L.q := by unfold width;omega
      have hi:x/width L.q<L.q+2 := (Nat.div_lt_iff_lt_mul hb).mpr hx
      have hj:x%width L.q<width L.q := Nat.mod_lt _ hb
      have he:x=x/width L.q*width L.q+x%width L.q := by rw [Nat.mul_comm]; exact (Nat.mod_add_div x (width L.q)).symm.trans (Nat.add_comm _ _)
      
      rw [he,rankPrefix_same_bits hRW hOW (z:=x/width L.q) (by omega) hj] at hw
      rw [he,rankPrefix_same_bits hRV hOV (z:=x/width L.q) (by omega) hj]
      unfold bitAt at hw ⊢
      rw [rankWord_bit hOW (by omega) hj] at hw
      rw [rankWord_bit hOV (by omega) hj]
      have hE : RW.getD (x/width L.q) []=RV.getD (x/width L.q) [] := by
        have a:=hOW.2.1 _ hi; have b:=hOV.2.1 _ hi
        exact beValue_injective (a.1.trans b.1.symm) (a.2.trans b.2.symm)
      rw [←hE];exact hw
    · exact (hrow i z hi hz).mp hh
    · exact hsize.2
  · intro hvbit
    by_cases hx:x<R
    · obtain ⟨RW,hRW,hOW⟩:=supplied_rank_decode L H F W t hc
      obtain ⟨RV,hRV,hOV⟩:=supplied_rank_decode L H F V (t+1) hv
      have hb:0<width L.q := by unfold width;omega
      have hi:x/width L.q<L.q+2 := (Nat.div_lt_iff_lt_mul hb).mpr hx
      have hj:x%width L.q<width L.q := Nat.mod_lt _ hb
      have he:x=x/width L.q*width L.q+x%width L.q := by rw [Nat.mul_comm]; exact (Nat.mod_add_div x (width L.q)).symm.trans (Nat.add_comm _ _)
      refine Or.inl ⟨hx,?_⟩
      
      rw [he,rankPrefix_same_bits hRW hOW (z:=x/width L.q) (by omega) hj]
      rw [he,rankPrefix_same_bits hRV hOV (z:=x/width L.q) (by omega) hj] at hvbit
      unfold bitAt at hvbit ⊢
      rw [rankWord_bit hOV (by omega) hj] at hvbit
      rw [rankWord_bit hOW (by omega) hj]
      have hE : RW.getD (x/width L.q) []=RV.getD (x/width L.q) [] := by
        have a:=hOW.2.1 _ hi; have b:=hOV.2.1 _ hi
        exact beValue_injective (a.1.trans b.1.symm) (a.2.trans b.2.symm)
      rw [hE];exact hvbit
    · by_cases hm:x=R+(t+2)*B
      · exact Or.inr (Or.inr hm)
      · have hlt : x<V.length := by
          unfold bitAt at hvbit
          exact ATG.CanonicalStrings.rawBit_lt hvbit
        have hlt':x-R<(t+2)*B := by rw [hsize.1] at hlt;omega
        let i:=(x-R)/B
        let z:=(x-R)%B
        have hi:i≤t+1 := by have := (Nat.div_lt_iff_lt_mul hBpos).mpr hlt';omega
        have hz:z<B := Nat.mod_lt _ hBpos
        have he:x=R+i*B+z := by
          have hh:=Nat.mod_add_div (x-R) B
          change z+B*i=x-R at hh
          rw [Nat.mul_comm] at hh;omega
        exact Or.inr (Or.inl ⟨i,hi,z,hz,he,(hrow i z hi hz).mpr (he ▸ hvbit)⟩)

#print axioms hardNewRowBit_exact
#print axioms hardExtendBit_exact
end
end PaperI.HardNative
