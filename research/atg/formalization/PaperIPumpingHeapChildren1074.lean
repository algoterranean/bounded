import PaperIPumpingHeapCoords1074

namespace ATG.PaperIPumpingHeapCoords1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare
open ATGPaperIIICNBarePow ATGPaperIIICNBareRecords ATGPaperIIICNBareLaws
open ATGPaperIIICNBarePadding ATGPaperIIIBitGuardModel
set_option maxHeartbeats 1500000

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include F HV ss

def dbl (M : Model) (x : M.Num) := M.add x x

theorem dbl_add (x y : M.Num) : dbl M (M.add x y)=M.add (dbl M x) (dbl M y) := by
  simp only [dbl,←two_mul F HV ss]
  exact mul_add F HV ss _ _ _

theorem dbl_suc (x : M.Num) : dbl M (suc M x)=suc M (suc M (dbl M x)) := by
  unfold dbl
  rw [suc_add F HV ss,F.B4]

theorem dbl_strict (x y : M.Num) (h : strict M x y) : strict M (dbl M x) (dbl M y) := by
  unfold dbl
  rw [←two_mul F HV ss,←two_mul F HV ss,mul_comm F HV ss (nv M 2) x,mul_comm F HV ss (nv M 2) y]
  exact mul_strict F HV ss x y (nv M 2) h (two_positive F)

theorem dbl_mono (x y : M.Num) (h : M.le x y) : M.le (dbl M x) (dbl M y) := by
  unfold dbl
  rw [←two_mul F HV ss,←two_mul F HV ss]
  exact mul_mono_left F HV ss _ _ _ h

theorem odd_lt_dbl (x y : M.Num) (h : strict M x y) : strict M (suc M (dbl M x)) (dbl M y) := by
  have hm:=dbl_mono F HV ss (suc M x) y (suc_le_of_strict F _ _ h)
  rw [dbl_suc F HV ss] at hm
  exact strict_le_trans F HV ss _ _ _ ((F.B11 _ _).mp (le_refl F _)) hm

def start (M : Model) {ss : SEnv M} {j n u : M.Num} (C : Coord M ss j n u) := M.mul C.o C.b
def finish (M : Model) {ss : SEnv M} {j n u : M.Num} (C : Coord M ss j n u) := M.mul (suc M C.o) C.b

theorem coord_span (j n u : M.Num) (C : Coord M ss j n u) :
    strict M (start M C) (finish M C) ∧ M.le (finish M C) n := by
  refine ⟨mul_strict F HV ss _ _ _ ((F.B11 _ _).mp (le_refl F _)) (cn_positive F HV ss _ _ C.height),?_⟩
  exact Eq.mp (congrArg (fun n=>M.le (finish M C) n) C.product)
    (mul_mono F HV ss _ _ _ (suc_le_of_strict F _ _ C.offset))

/-- Children get the same depth power doubled and the same exact
remaining span halved. Both new rows are genuine coordinates, and
their intervals partition the parent's interval. -/
theorem coord_children (j n u : M.Num) (C : Coord M ss j n u)
    (hi : strict M u n) :
    ∃ L : Coord M ss j n (dbl M u), ∃ R : Coord M ss j n (suc M (dbl M u)),
      L.d=suc M C.d ∧ R.d=suc M C.d ∧
      suc M L.h=C.h ∧ L.h=R.h ∧
      start M L=start M C ∧ finish M L=start M R ∧ finish M R=finish M C := by
  have hb : C.b≠M.one := by
    intro he
    have hn: M.le n u := (coord_leaf_iff F HV ss j n u C).mp he
    exact hi.2 (F.B7 _ _ hi.1 hn)
  have hh : C.h≠M.zero := by
    intro e
    have hz:Rel M cnExp ss M.zero C.b := e ▸ C.height
    exact hb (cn_functional F HV ss _ _ _ hz (cn_zero M ss))
  obtain ⟨k,_,hk⟩:=F.B12 C.h hh
  have hr : Rel M cnExp ss (suc M k) C.b := hk.symm ▸ C.height
  obtain ⟨v,hv,hV,hB⟩:=cn_backward F HV ss k C.b hr
  have he : M.add (suc M C.d) k=j := by
    rw [suc_add F HV ss,←F.B4,hk,C.exponent]
  have hp : M.mul (dbl M C.a) v=n := by
    unfold dbl
    rw [add_mul F HV ss,←mul_add F HV ss,←hB,C.product]
  have had : M.add (dbl M C.a) (dbl M C.o)=dbl M u := by
    rw [←dbl_add F HV ss,C.address]
  have har : M.add (dbl M C.a) (suc M (dbl M C.o))=suc M (dbl M u) := by
    rw [F.B4,had]
  let L : Coord M ss j n (dbl M u) :=
    ⟨suc M C.d,k,dbl M C.a,v,dbl M C.o,cn_forward F HV ss _ _ C.depth,hV,he,hp,had,
      dbl_strict F HV ss _ _ C.offset⟩
  let R : Coord M ss j n (suc M (dbl M u)) :=
    ⟨suc M C.d,k,dbl M C.a,v,suc M (dbl M C.o),cn_forward F HV ss _ _ C.depth,hV,he,hp,har,
      odd_lt_dbl F HV ss _ _ C.offset⟩
  refine ⟨L,R,rfl,rfl,hk,rfl,?_,rfl,?_⟩
  · change M.mul (dbl M C.o) v=M.mul C.o C.b
    unfold dbl
    rw [add_mul F HV ss,←mul_add F HV ss,←hB]
  · change M.mul (suc M (suc M (dbl M C.o))) v=M.mul (suc M C.o) C.b
    rw [←dbl_suc F HV ss]
    unfold dbl
    rw [add_mul F HV ss,←mul_add F HV ss,←hB]

#print axioms coord_span
#print axioms coord_children
end ATG.PaperIPumpingHeapCoords1074
