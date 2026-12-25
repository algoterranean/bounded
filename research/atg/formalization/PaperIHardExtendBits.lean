import PaperIHardExtendPhysical

/-! Literal bounded relation specifying the enlarged history. Old state
bits are read at their old physical stride; the new last state is selected
using the actual raw transition destination and rank bits. -/
namespace PaperI.HardNative
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open ATG.TwoSorted
noncomputable section
set_option maxHeartbeats 1500000

def hardStride (q n t : Nat) := q+2+(n+2)+8*(t+1)
def hardBase (q b n t i : Nat) := (q+2)*b+i*hardStride q n t

theorem hardStride_exact (q n t : Nat) : hardStride q n t=(wireCodec .search q n t).size := by
  simp [hardStride,wireCodec_size,tapes,outWidth];omega

theorem hardBase_exact (q n t i : Nat) : hardBase q (width q) n t i=rowBase .search q n t i := by
  unfold hardBase rowBase;rw [hardStride_exact]

def hardStateRead (q b n t : Nat) (W : Bits) (i c : Nat) : Prop :=
  bitAt W (hardBase q b n t i+c)

def hardNextRead (q b n t : Nat) (E W : Bits) (c : Nat) : Prop :=
  ∃ a≤q+1,hardStateRead q b n t W t a ∧
    ((q≤a∧c=a) ∨
      (a<q∧∀ j<b,bitAt E (q+1+(36*a+9*(if t=0 then 0 else 1))*(b+12)+j)↔bitAt W (c*b+j)))

theorem hardInputSymbol (L : Layout) (t : Nat) :
    inputSymbol (hardLongInput L.h) (min t (L.h+1)) = if t=0 then 0 else 1 := by
  by_cases ht:t=0
  · simp [ht,inputSymbol]
  · have hp : min t (L.h+1)≠0 := by omega
    have hl : min t (L.h+1)≤(hardLongInput L.h).length := by simp [hardLongInput]
    simp [ht,inputSymbol,hp,hl,hardLongInput,List.getD_eq_getElem?_getD,List.getElem?_replicate,bitNat]; split <;> rfl

theorem hardNextRead_exact (L : Layout) (H : Fits L) (W : Bits) (t c : Nat)
    (hc : checkPackedTrace .search (marked L) (mark (hardLongInput L.h)) t W=true)
    (hs : c≤L.q+1) :
    hardNextRead L.q (width L.q) (L.h+1) t (marked L) W c↔
      c=longState L (hardLongInput L.h) (t+1) := by
  let F:=hardLongInput L.h
  have hn : L.h<F.length := by simp [F,hardLongInput]
  let a:=longState L F t
  have ha : a≤L.q+1 := longState_bound L H F hn t
  have read (v : Nat) (hv:v≤L.q+1) :
      hardStateRead L.q (width L.q) (L.h+1) t W t v↔v=a := by
    unfold hardStateRead bitAt
    rw [hardBase_exact,←rowBaseN_exact]
    have hlen:F.length=L.h+1 := by simp [F,hardLongInput]
    rw [←hlen]
    exact (supplied_packed_state L H F W t t v hc le_rfl hv).trans (by rw [runAt_long_simple L H F hn];rfl)
  have stepEq : runAt L F 0 (t+1)=step .search (some (code L)) F (cfg 0 a (min t (L.h+1)) []) := by
    rw [runAt,runAt_long_simple L H F hn]
  by_cases h:a<L.q
  · let r:=36*a+9*(if t=0 then 0 else 1)
    have hr:r<(code L).rows.length := by
      rw [(parseMarked_rows (marked_valid L H)).1,search_scans]
      unfold r
      change 36*a+9*(if t=0 then 0 else 1)<L.q*36
      split <;> omega
    obtain ⟨R,hpre,hR⟩ := supplied_rank_decode L H F W t hc
    have hdest := parsed_dest_bits (marked_valid L H) hr hR hpre hs
    have hstep : longState L F (t+1)=((code L).rows.getD r (defaultRow L.q)).dest := by
      unfold longState
      rw [stepEq]
      unfold step actualRule
      change (if a<L.q then applyRow .search F (cfg 0 a (min t (L.h+1)) [])
          ((code L).rows.getD (rowIndex .search a (inputSymbol F (min t (L.h+1))) (scannedWork .search (cfg 0 a (min t (L.h+1)) []))) (defaultRow L.q))
        else cfg 0 a (min t (L.h+1)) []).state=_
      rw [if_pos h,cfg_scan,hardInputSymbol L t]
      have he : rowIndex .search a (if t=0 then 0 else 1) [0,0]=r := by
        unfold rowIndex scanCode r
        rw [search_scans]
        simp
        omega
      rw [he]
      rfl
    rw [hstep]
    unfold hardNextRead
    constructor
    · rintro ⟨v,hv,hvbit,ho⟩
      have he: v=a := (read v hv).mp hvbit
      subst v
      rcases ho with ⟨hn,he⟩|⟨_,hh⟩
      · omega
      · apply hdest.mp
        intro j hj
        exact hh j hj
    · intro hc'
      exact ⟨a,ha,(read a ha).mpr rfl,Or.inr ⟨h,fun j hj=>(hdest.mpr hc') j hj⟩⟩
  · have hnext : longState L F (t+1)=a := by
      unfold longState
      rw [stepEq,terminal_frozen (by change L.q≤a;omega)]
      rfl
    rw [hnext]
    constructor
    · rintro ⟨v,hv,hvbit,ho⟩
      have he: v=a := (read v hv).mp hvbit
      subst v
      rcases ho with ⟨_,h⟩|⟨h',_⟩
      · exact h
      · contradiction
    · intro he
      exact ⟨a,ha,(read a ha).mpr rfl,Or.inl ⟨by omega,he⟩⟩

#print axioms hardStride_exact
#print axioms hardBase_exact
#print axioms hardInputSymbol
#print axioms hardNextRead_exact
end
end PaperI.HardNative
