import PaperIPumpingHeapChildren1074

namespace ATG.PaperIPumpingHeapCoords1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare
open ATGPaperIIICNBarePow ATGPaperIIICNBareRecords ATGPaperIIICNBareLaws
open ATGPaperIIICNBarePadding ATGPaperIIIBitGuardModel
set_option maxHeartbeats 1500000

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include F HV ss

def leftRow (M : Model) (r : M.Num) := suc M (dbl M r)
def rightRow (M : Model) (r : M.Num) := suc M (leftRow M r)
def Par (M : Model) (r p : M.Num) : Prop :=
  (r=M.zero ∧ p=M.zero) ∨ (r=leftRow M p ∨ r=rightRow M p)

theorem leftRow_pos (r : M.Num) : strict M r (leftRow M r) := by
  unfold leftRow
  exact (F.B11 _ _).mp (F.B8 _ _)

theorem rightRow_pos (r : M.Num) : strict M r (rightRow M r) := by
  exact strict_le_trans F HV ss _ _ _ (leftRow_pos F HV ss r) (le_suc F _ _ (le_refl F _))

theorem parent_exists (r : M.Num) : ∃ p,Par M r p := by
  by_cases h:r=M.zero
  · exact ⟨M.zero,Or.inl ⟨h,rfl⟩⟩
  obtain ⟨y,_,hy⟩:=F.B12 r h
  obtain ⟨p,_,e,_,he,hr⟩:=divmod_total F HV ss y (nv M 2) (two_positive F)
  have hTwo: nv M 2=suc M M.one:=nv_two F HV ss
  have hE:M.le e M.one:= (F.B11 _ _).mpr (hTwo ▸ hr)
  have hone : suc M M.zero=M.one := zero_add F HV ss _
  rcases (le_suc_split F e M.zero).mp (hone.symm ▸ hE) with h0|h1
  · have hz:=F.B7 _ _ h0 (F.B9 _)
    subst e
    rw [F.B3,two_mul F HV ss] at he
    exact ⟨p,Or.inr (Or.inl (by rw [leftRow,dbl,←he,hy]))⟩
  · have hOne : e=M.one:=h1.trans hone
    have hy' : y=suc M (dbl M p):=by rw [he,hOne,two_mul F HV ss];rfl
    exact ⟨p,Or.inr (Or.inr (hy.symm.trans (congrArg (suc M) hy')))⟩

theorem parent_lt (r p : M.Num) (hr:r≠M.zero) (h : Par M r p) :
    strict M p r := by
  rcases h with h|h|h
  · exact False.elim (hr h.1)
  · exact h.symm ▸ leftRow_pos F HV ss p
  · exact h.symm ▸ rightRow_pos F HV ss p

theorem left_before_right (r : M.Num) : strict M (leftRow M r) (rightRow M r) :=
  (F.B11 _ _).mp (le_refl F _)

theorem row_order (p q : M.Num) (h : strict M p q) :
    strict M (rightRow M p) (leftRow M q) := by
  have hd:=dbl_mono F HV ss (suc M p) q (suc_le_of_strict F _ _ h)
  rw [dbl_suc F HV ss] at hd
  exact (F.B11 _ _).mp hd

theorem parent_unique (r p q : M.Num) (hP : Par M r p) (hQ : Par M r q) : p=q := by
  by_cases hr:r=M.zero
  · have hp:p=M.zero:=by
      rcases hP with h|h|h
      · exact h.2
      · exact False.elim (F.B1 _ (h.symm.trans hr))
      · exact False.elim (F.B1 _ (h.symm.trans hr))
    subst p
    rcases hQ with h|h|h
    · exact h.2.symm
    · exact False.elim (F.B1 _ (h.symm.trans hr))
    · exact False.elim (F.B1 _ (h.symm.trans hr))
  have hbound (t:M.Num)(h:Par M r t) :
      M.le (leftRow M t) r ∧ M.le r (rightRow M t) := by
    rcases h with h|h|h
    · exact False.elim (hr h.1)
    · exact ⟨h.symm ▸ le_refl F _,h.symm ▸ (left_before_right F HV ss t).1⟩
    · exact ⟨h.symm ▸ (left_before_right F HV ss t).1,h.symm ▸ le_refl F _⟩
  have hp:=hbound p hP
  have hq:=hbound q hQ
  by_contra hne
  rcases F.B10 p q with h|h
  · have hn:=row_order F HV ss p q ⟨h,hne⟩
    exact hn.2 (F.B7 _ _ hn.1 (le_trans F HV ss _ _ _ hq.1 hp.2))
  · have hn:=row_order F HV ss q p ⟨h,Ne.symm hne⟩
    exact hn.2 (F.B7 _ _ hn.1 (le_trans F HV ss _ _ _ hp.1 hq.2))

theorem left_suc (p : M.Num) : suc M (leftRow M p)=dbl M (suc M p) :=
  (dbl_suc F HV ss p).symm

theorem right_suc (p : M.Num) : suc M (rightRow M p)=suc M (dbl M (suc M p)) := by
  unfold rightRow
  rw [left_suc F HV ss]

theorem parent_internal (r p n : M.Num) (hr:r≠M.zero)
    (h : Par M r p) (hbound : strict M (suc M r) (dbl M n)) :
    strict M (suc M p) n := by
  have hl : M.le (dbl M (suc M p)) (suc M r) := by
    rcases h with h|h|h
    · exact False.elim (hr h.1)
    · rw [h,left_suc F HV ss];exact le_refl F _
    · rw [h,right_suc F HV ss];exact le_suc F _ _ (le_refl F _)
  have hlt:=le_strict_trans F HV ss _ _ _ hl hbound
  rcases F.B10 (suc M p) n with hle|hle
  · refine ⟨hle,?_⟩
    intro he
    have hs : dbl M (suc M p)=dbl M n:=congrArg (dbl M) he
    exact hlt.2 hs
  · exact False.elim (hlt.2 (F.B7 _ _ hlt.1 (dbl_mono F HV ss _ _ hle)))

theorem root_span (j n : M.Num) (hn : Rel M cnExp ss j n)
    (C : Coord M ss j n M.one) :
    C.o=M.zero ∧ C.b=n ∧ C.d=M.zero ∧ C.h=j := by
  let R : Coord M ss j n M.one :=
    ⟨M.zero,j,M.one,n,M.zero,cn_zero M ss,hn,zero_add F HV ss j,
      one_mul F HV ss n,F.B3 _,one_positive F HV ss⟩
  have h:=coord_unique F HV ss j n M.one C R
  exact ⟨h.2.1,h.2.2.2.2,h.2.2.1,h.2.2.2.1⟩

#print axioms parent_exists
#print axioms parent_lt
#print axioms parent_unique
#print axioms parent_internal
#print axioms root_span
end ATG.PaperIPumpingHeapCoords1074
