import PaperIPumpingTables1073
import PaperIIICNBarePadding

/-! Exact arithmetic coordinates of a perfect binary heap in every
bare V0 model, using only an already represented final exponent.
No EXP totality, externally supplied heap or recursion is assumed. -/
namespace ATG.PaperIPumpingHeapCoords1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare
open ATGPaperIIICNBarePow ATGPaperIIICNBareRecords ATGPaperIIICNBareLaws
open ATGPaperIIICNBarePadding ATGPaperIIIBitGuardModel ATGPaperIIIBitGuard
set_option maxHeartbeats 1500000

structure Coord (M : Model) (ss : SEnv M) (j n u : M.Num) where
  d : M.Num
  h : M.Num
  a : M.Num
  b : M.Num
  o : M.Num
  depth : Rel M cnExp ss d a
  height : Rel M cnExp ss h b
  exponent : M.add d h=j
  product : M.mul a b=n
  address : M.add a o=u
  offset : strict M o a

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include F HV ss

theorem coord_base_le (j n u : M.Num) (C : Coord M ss j n u) : M.le C.a u :=
  Eq.mp (congrArg (fun v => M.le C.a v) C.address) (F.B8 _ _)

theorem coord_upper (j n u : M.Num) (C : Coord M ss j n u) :
    strict M u (M.add C.a C.a) := by
  have h := add_strict_left F HV ss C.o C.a C.a C.offset
  rw [C.address] at h
  exact h

theorem coord_exists (j n u : M.Num) (hn : Rel M cnExp ss j n)
    (hu : strict M M.zero u) (hbound : strict M u (M.add n n)) :
    Nonempty (Coord M ss j n u) := by
  have h1u:=one_le_positive F HV ss u hu
  let L:=cn_graphLaws M HV ss
  obtain ⟨k,_,v,_,hv,huv,hprev⟩:=bracket_total F HV ss cnExp L u
  rcases hprev with h0|⟨d,_,a,ha,hk,hA⟩
  · subst k
    have he:=L.functional _ _ _ hv L.zero
    subst v
    exact False.elim (huv.2 (F.B7 _ _ huv.1 h1u))
  have he:=L.functional _ _ _ hv (hk ▸ L.forward _ _ hA)
  have hupper:strict M u (M.add a a):=he ▸ huv
  have hAn : M.le a n := by
    rcases F.B10 a n with hle|hle
    · exact hle
    · by_cases h:a=n
      · rw [h]; exact le_refl F n
      · have hgap:=pow2_gap F HV ss n a (cn_image_pow2 F HV ss j n hn)
          (cn_image_pow2 F HV ss d a hA) ⟨hle,Ne.symm h⟩
        rw [two_mul F HV ss] at hgap
        exact False.elim (hbound.2 (F.B7 _ _ hbound.1
          (le_trans F HV ss _ _ _ hgap ha)))
  have hd:=cn_index_mono F HV ss d j a n hA hn hAn
  obtain ⟨h,hh⟩:=(le_difference F HV ss d j).mp hd
  have hhj:M.le h j:=by rw [←hh,add_comm F HV ss];exact F.B8 _ _
  obtain ⟨b,hb,hB⟩:=powers_below F HV ss cnExp L j n hn h hhj
  have hprod:=cn_functional F HV ss j (M.mul a b) n
    (hh ▸ cn_add F HV ss d h a b hA hB) hn
  obtain ⟨o,ho⟩:=(le_difference F HV ss a u).mp ha
  have hoA : strict M o a := by
    rw [←ho] at hupper
    exact strict_cancel_add_left F HV ss a o a hupper
  exact ⟨⟨d,h,a,b,o,hA,hB,hh,hprod,ho,hoA⟩⟩

theorem coord_unique (j n u : M.Num) (C D : Coord M ss j n u) :
    C.a=D.a ∧ C.o=D.o ∧ C.d=D.d ∧ C.h=D.h ∧ C.b=D.b := by
  have hCA:=cn_image_pow2 F HV ss C.d C.a C.depth
  have hDA:=cn_image_pow2 F HV ss D.d D.a D.depth
  have ha:C.a=D.a:=by
    by_contra he
    rcases F.B10 C.a D.a with h|h
    · have hg:=pow2_gap F HV ss C.a D.a hCA hDA ⟨h,he⟩
      rw [two_mul F HV ss] at hg
      have hu:=coord_upper F HV ss j n u C
      exact hu.2 (F.B7 _ _ hu.1 (le_trans F HV ss _ _ _ hg (coord_base_le F HV ss j n u D)))
    · have hg:=pow2_gap F HV ss D.a C.a hDA hCA ⟨h,Ne.symm he⟩
      rw [two_mul F HV ss] at hg
      have hu:=coord_upper F HV ss j n u D
      exact hu.2 (F.B7 _ _ hu.1 (le_trans F HV ss _ _ _ hg (coord_base_le F HV ss j n u C)))
  have ho : C.o=D.o:=add_cancel_left F HV ss C.a _ _ (by rw [C.address,ha,D.address])
  have hd : C.d=D.d:=F.B7 _ _
    (cn_index_mono F HV ss _ _ _ _ C.depth D.depth (ha.symm ▸ le_refl F _))
    (cn_index_mono F HV ss _ _ _ _ D.depth C.depth (ha ▸ le_refl F _))
  have hh : C.h=D.h:=add_cancel_left F HV ss C.d _ _ (by rw [C.exponent,hd,D.exponent])
  have hb : C.b=D.b:=cn_functional F HV ss _ _ _ C.height (hh.symm ▸ D.height)
  exact ⟨ha,ho,hd,hh,hb⟩

theorem coord_height_le (j n u : M.Num) (C : Coord M ss j n u) :
    M.le C.h j := by
  have h : M.le C.h (M.add C.d C.h) := by rw [add_comm F HV ss];exact F.B8 _ _
  exact Eq.mp (congrArg (fun v=>M.le C.h v) C.exponent) h

theorem coord_span_le (j n u : M.Num) (C : Coord M ss j n u) :
    M.le C.b n := Eq.mp (congrArg (fun v=>M.le C.b v) C.product)
      (mul_le_of_pos_left F HV ss C.a C.b (cn_positive F HV ss _ _ C.depth))

theorem coord_leaf_iff (j n u : M.Num) (C : Coord M ss j n u) :
    C.b=M.one ↔ M.le n u := by
  constructor
  · intro hb
    have hAn : C.a=n := by simpa [hb,mul_one F HV ss] using C.product
    exact Eq.mp (congrArg (fun v=>M.le v u) hAn) (coord_base_le F HV ss j n u C)
  · intro hnu
    by_contra hb
    have hb1 : strict M M.one C.b :=
      ⟨one_le_positive F HV ss _ (cn_positive F HV ss _ _ C.height),Ne.symm hb⟩
    have hb2:=suc_le_of_strict F _ _ hb1
    rw [←nv_two F HV ss] at hb2
    have hle:=mul_mono_left F HV ss (nv M 2) C.b C.a hb2
    rw [mul_comm F HV ss C.a (nv M 2),two_mul F HV ss,C.product] at hle
    have hu:=coord_upper F HV ss j n u C
    exact hu.2 (F.B7 _ _ hu.1 (le_trans F HV ss _ _ _ hle hnu))

#print axioms coord_exists
#print axioms coord_unique
#print axioms coord_height_le
#print axioms coord_span_le
#print axioms coord_leaf_iff
end ATG.PaperIPumpingHeapCoords1074
