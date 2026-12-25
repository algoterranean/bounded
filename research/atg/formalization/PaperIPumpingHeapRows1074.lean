import PaperIPumpingHeapIndex1074
import PaperIPumpingHeapSelector1074

namespace ATG.PaperIPumpingHeapCoords1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingHeapSelector1074 ATG.PaperIPumpingTables1073
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBarePow ATGPaperIIICNExponent
open ATG.GuardedResourcePrograms ATGPaperIIICNBare ATGPaperIIIPureBitLength ATGPaperIIICNBarePadding ATGPaperIIICNBareLaws ATGPaperIIIBitGuardModel
set_option maxHeartbeats 1000000
noncomputable section

variable {M : Model} (A : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include A HV ss

theorem row_suc_bound (r N n : M.Num)(hr:strict M r N)(hN:suc M N=dbl M n):
    strict M (suc M r) (dbl M n):=by
  rw [←hN]
  exact le_strict_trans A HV ss _ _ _ (suc_le_of_strict A _ _ hr) ((A.B11 _ _).mp (le_refl A _))

theorem row_of_suc_bound (r N n : M.Num)(hr:strict M (suc M r) (dbl M n))(hN:suc M N=dbl M n):
    strict M r N:=by
  rw [←hN] at hr
  exact ⟨le_of_suc_le_suc A _ _ hr.1,fun h=>hr.2 (congrArg (suc M) h)⟩

def chosenLabel {j n r:M.Num}(C:Coord M ss j n (suc M r)):M.Num:=by classical exact if r=M.zero then M.zero else suc M C.h

theorem field_label {j n r:M.Num}(C:Coord M ss j n (suc M r)):
    FieldValue M ss j n r (nv M 0) (chosenLabel ss C) C:=by
  classical
  apply Or.inl
  refine ⟨rfl,?_⟩
  by_cases h:r=M.zero <;> simp [chosenLabel,h]

theorem field_start {j n r:M.Num}(C:Coord M ss j n (suc M r)):
    FieldValue M ss j n r (nv M 1) (start M C) C:=by
  exact Or.inr (Or.inl ⟨nv_one A HV ss,rfl⟩)

theorem field_finish {j n r:M.Num}(C:Coord M ss j n (suc M r)):
    FieldValue M ss j n r (nv M 2) (finish M C) C:=by
  exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))

theorem field_parent {j n r p:M.Num}(C:Coord M ss j n (suc M r))(hp:Par M r p):
    FieldValue M ss j n r (nv M 3) p C:=by
  refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,?_⟩)))
  rcases hp with h|h
  · exact Or.inl h
  · refine Or.inr ⟨?_,h⟩
    intro e
    rcases h with h|h
    · exact A.B1 _ (h.symm.trans e)
    · exact A.B1 _ (h.symm.trans e)

theorem field_left {j n r:M.Num}(C:Coord M ss j n (suc M r))(v:M.Num)
    (h:(C.b=M.one∧v=M.zero)∨(C.b≠M.one∧v=leftRow M r)):
    FieldValue M ss j n r (nv M 4) v C:=Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))))

theorem field_right {j n r:M.Num}(C:Coord M ss j n (suc M r))(v:M.Num)
    (h:(C.b=M.one∧v=M.zero)∨(C.b≠M.one∧v=rightRow M r)):
    FieldValue M ss j n r (nv M 5) v C:=Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,h⟩)))))

theorem field_branch {j n r:M.Num}(C:Coord M ss j n (suc M r))(v:M.Num)
    (h:(C.b=M.one∧v=M.zero)∨(C.b≠M.one∧v=M.one)):
    FieldValue M ss j n r (nv M 6) v C:=Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,h⟩)))))

theorem label_le {j J n r:M.Num}(C:Coord M ss j n (suc M r))(hj:strict M j J):
    M.le (chosenLabel ss C) J:=by
  classical
  unfold chosenLabel
  split
  · exact A.B9 _
  · exact le_trans A HV ss _ _ _ (suc_le_suc A _ _ (coord_height_le A HV ss _ _ _ C))
      (suc_le_of_strict A _ _ hj)

theorem leaf_height_zero {j n r:M.Num}(C:Coord M ss j n (suc M r))(hb:C.b=M.one):C.h=M.zero:=by
  have h:=cn_index_mono A HV ss C.h M.zero C.b M.one C.height (cn_zero M ss) (hb.symm ▸ le_refl A _)
  exact A.B7 _ _ h (A.B9 _)

theorem coord_cast_h {j n u v:M.Num}(C:Coord M ss j n u)(he:u=v):
    (he ▸ C : Coord M ss j n v).h=C.h:=by cases he;rfl
theorem coord_cast_start {j n u v:M.Num}(C:Coord M ss j n u)(he:u=v):
    start M (he ▸ C : Coord M ss j n v)=start M C:=by cases he;rfl
theorem coord_cast_finish {j n u v:M.Num}(C:Coord M ss j n u)(he:u=v):
    finish M (he ▸ C : Coord M ss j n v)=finish M C:=by cases he;rfl

theorem heap_row (j J n N : M.Num)(P W T B:M.Str)
    (hn:Rel M cnExp ss j n)(hj:strict M j J)(hN:suc M N=dbl M n)
    (hW:∀ i,strict M i n→¬M.bit i W)
    (HT:∀ a t,M.bit (pairM M a t) T↔termRule M a t)
    (HB:∀ a b c,M.bit (idxM M a b c) B↔binRule M J a b c)
    (get:∀ r,strict M r N→∀ C:Coord M ss j n (suc M r),∀ k:Nat,∀ v,
      FieldValue M ss j n r (nv M k) v C→M.le v (capM M (suc M J) n N)∧pbit M P r k v)
    (r:M.Num)(hr:strict M r N):
    Row M (suc M J) n N P W T B r:=by
  classical
  obtain ⟨C⟩:=coord_exists A HV ss j n (suc M r) hn ((A.B11 _ _).mp (A.B9 _)) (row_suc_bound A HV ss _ _ _ hr hN)
  obtain ⟨p,hp⟩:=parent_exists A HV ss r
  let a:=chosenLabel ss C
  let i:=start M C
  let k:=finish M C
  have hA:=get r hr C 0 a (field_label A HV ss C)
  have hI:=get r hr C 1 i (field_start A HV ss C)
  have hK:=get r hr C 2 k (field_finish A HV ss C)
  have hP:=get r hr C 3 p (field_parent A HV ss C hp)
  have ha:= (A.B11 _ _).mp (label_le A HV ss C hj)
  have hspan:=coord_span A HV ss _ _ _ C
  have hparent : r=M.zero∨strict M p r∧pbit M P p 6 M.one∧(pbit M P p 4 r∨pbit M P p 5 r):=by
    by_cases hz:r=M.zero
    · exact Or.inl hz
    · have hpR:=parent_lt A HV ss r p hz hp
      have hpN:=strict_le_trans A HV ss _ _ _ hpR hr.1
      have hpi:=parent_internal A HV ss r p n hz hp (row_suc_bound A HV ss _ _ _ hr hN)
      obtain ⟨D⟩:=coord_exists A HV ss j n (suc M p) hn ((A.B11 _ _).mp (A.B9 _)) (row_suc_bound A HV ss _ _ _ hpN hN)
      have hD:D.b≠M.one:=fun hb=>hpi.2 (A.B7 _ _ hpi.1 ((coord_leaf_iff A HV ss _ _ _ D).mp hb))
      have hB:=(get p hpN D 6 M.one (field_branch A HV ss D _ (.inr ⟨hD,rfl⟩))).2
      refine Or.inr ⟨hpR,hB,?_⟩
      rcases hp with h|h|h
      · exact False.elim (hz h.1)
      · exact Or.inl (get p hpN D 4 r (field_left A HV ss D _ (.inr ⟨hD,h⟩))).2
      · exact Or.inr (get p hpN D 5 r (field_right A HV ss D _ (.inr ⟨hD,h⟩))).2
  by_cases hb:C.b=M.one
  · have hL:=get r hr C 4 M.zero (field_left A HV ss C _ (.inl ⟨hb,rfl⟩))
    have hR:=get r hr C 5 M.zero (field_right A HV ss C _ (.inl ⟨hb,rfl⟩))
    have hB:=get r hr C 6 M.zero (field_branch A HV ss C _ (.inl ⟨hb,rfl⟩))
    refine ⟨a,hA.1,i,hI.1,k,hK.1,p,hP.1,M.zero,hL.1,M.zero,hR.1,M.zero,hB.1,
      hA.2,hI.2,hK.2,hP.2,hL.2,hR.2,hB.2,ha,hspan.1,hspan.2,?_,hparent⟩
    have hk:k=suc M i:=by simp [k,i,start,finish,hb,mul_one A HV ss]
    have hi:strict M i n:=strict_le_trans A HV ss _ _ _ hspan.1 hspan.2
    have hl:a=M.zero∨a=M.one:=by
      have h:=leaf_height_zero A HV ss C hb
      by_cases hz:r=M.zero
      · exact Or.inl (by simp [a,chosenLabel,hz])
      · exact Or.inr (by simp [a,chosenLabel,hz,h,suc,zero_add A HV ss])
    exact Or.inl ⟨rfl,hk,Or.inr ⟨hW i hi,(HT a M.zero).mpr ⟨hl,rfl⟩⟩⟩
  · have hInt:strict M (suc M r) n:=by
      have hn':¬M.le n (suc M r):=fun h=>hb ((coord_leaf_iff A HV ss _ _ _ C).mpr h)
      rcases A.B10 (suc M r) n with h|h
      · exact ⟨h,fun he=>hn' (he ▸ le_refl A _)⟩
      · exact False.elim (hn' h)
    let l:=leftRow M r
    let rr:=rightRow M r
    have hlN:strict M l N:=row_of_suc_bound A HV ss _ _ _ (by
      rw [show suc M l=dbl M (suc M r) from left_suc A HV ss _]
      exact dbl_strict A HV ss _ _ hInt) hN
    have hrN:strict M rr N:=row_of_suc_bound A HV ss _ _ _ (by
      rw [show suc M rr=suc M (dbl M (suc M r)) from right_suc A HV ss _]
      exact odd_lt_dbl A HV ss _ _ hInt) hN
    obtain ⟨L,R,hdL,hdR,hhL,hhR,hsL,hsR,hkR⟩:=coord_children A HV ss _ _ _ C hInt
    let L':Coord M ss j n (suc M l):=(left_suc A HV ss r).symm ▸ L
    let R':Coord M ss j n (suc M rr):=(right_suc A HV ss r).symm ▸ R
    have hLp:Par M l r:=Or.inr (Or.inl rfl)
    have hRp:Par M rr r:=Or.inr (Or.inr rfl)
    have hs:=get l hlN L' 2 (finish M L') (field_finish A HV ss L')
    have hAL:=get l hlN L' 0 (chosenLabel ss L') (field_label A HV ss L')
    have hAR:=get rr hrN R' 0 (chosenLabel ss R') (field_label A HV ss R')
    have hLI:=(get l hlN L' 1 (start M L') (field_start A HV ss L')).2
    have hRK:=(get rr hrN R' 2 (finish M R') (field_finish A HV ss R')).2
    have hRI:=(get rr hrN R' 1 (start M R') (field_start A HV ss R')).2
    have hL:=get r hr C 4 l (field_left A HV ss C _ (.inr ⟨hb,rfl⟩))
    have hR:=get r hr C 5 rr (field_right A HV ss C _ (.inr ⟨hb,rfl⟩))
    have hB:=get r hr C 6 M.one (field_branch A HV ss C _ (.inr ⟨hb,rfl⟩))
    refine ⟨a,hA.1,i,hI.1,k,hK.1,p,hP.1,l,hL.1,rr,hR.1,M.one,hB.1,
      hA.2,hI.2,hK.2,hP.2,hL.2,hR.2,hB.2,ha,hspan.1,hspan.2,?_,hparent⟩
    have heL:L'.h=L.h:=coord_cast_h A HV ss L _
    have heR:R'.h=R.h:=coord_cast_h A HV ss R _
    have hAL':chosenLabel ss L'=suc M L.h:=by simp [chosenLabel,l,leftRow,A.B1 _,heL]
    have hAR':chosenLabel ss R'=suc M R.h:=by simp [chosenLabel,rr,rightRow,A.B1 _,heR]
    have hSL:start M L'=i:=(coord_cast_start A HV ss L _).trans hsL
    have hSR:finish M L'=start M R':=(coord_cast_finish A HV ss L _).trans (hsR.trans (coord_cast_start A HV ss R _).symm)
    have hKR:finish M R'=k:=(coord_cast_finish A HV ss R _).trans hkR
    have hRule:binRule M J a (chosenLabel ss L') (chosenLabel ss R'):=by
      refine ⟨by rw [hAL',hAR',hhR],by rw [hAL'];exact A.B1 _,label_le A HV ss L' hj,?_⟩
      by_cases hz:r=M.zero
      · exact Or.inl (by simp [a,chosenLabel,hz])
      · refine Or.inr ⟨?_,label_le A HV ss C hj⟩
        rw [hAL']
        simp [a,chosenLabel,hz,hhL]
    exact Or.inr ⟨rfl,leftRow_pos A HV ss r,hlN,rightRow_pos A HV ss r,hrN,(left_before_right A HV ss r).2,
      (get l hlN L' 3 r (field_parent A HV ss L' hLp)).2,(get rr hrN R' 3 r (field_parent A HV ss R' hRp)).2,
      hSL ▸ hLI,hKR ▸ hRK,finish M L',hs.1,chosenLabel ss L',hAL.1,chosenLabel ss R',hAR.1,
      hs.2,hSR.symm ▸ hRI,hAL.2,hAR.2,(HB _ _ _).mpr hRule⟩

#print axioms field_label
#print axioms field_parent
#print axioms label_le
#print axioms leaf_height_zero
#print axioms heap_row
end
end ATG.PaperIPumpingHeapCoords1074
