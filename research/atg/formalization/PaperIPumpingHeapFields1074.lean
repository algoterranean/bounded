import PaperIPumpingHeapIndex1074
import PaperIPumpingHeapSelector1074

namespace ATG.PaperIPumpingHeapCoords1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingHeapSelector1074
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIICNBare
open ATGPaperIIICNBarePow ATGPaperIIIPureBitLength ATGPaperIIICNExponent
set_option maxHeartbeats 1500000
noncomputable section

def label (M : Model) {ss : SEnv M} {j n r : M.Num} (C : Coord M ss j n (suc M r)) : M.Num := by
  classical exact if r=M.zero then M.zero else suc M C.h
def branch (M : Model) {ss : SEnv M} {j n u : M.Num} (C : Coord M ss j n u) : M.Num := by
  classical exact if C.b=M.one then M.zero else M.one
def lfield (M : Model) {ss : SEnv M} {j n r : M.Num} (C : Coord M ss j n (suc M r)) : M.Num := by
  classical exact if C.b=M.one then M.zero else leftRow M r
def rfield (M : Model) {ss : SEnv M} {j n r : M.Num} (C : Coord M ss j n (suc M r)) : M.Num := by
  classical exact if C.b=M.one then M.zero else rightRow M r

def value (M : Model) {ss : SEnv M} {j n r : M.Num} (C : Coord M ss j n (suc M r)) (p : M.Num) : Nat→M.Num
  | 0=>label M C
  | 1=>start M C
  | 2=>finish M C
  | 3=>p
  | 4=>lfield M C
  | 5=>rfield M C
  | _=>branch M C

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include F HV ss

theorem field_value_exact (j n r : M.Num) (C : Coord M ss j n (suc M r))
    (p : M.Num) (hp : Par M r p) (k : Nat) (hk:k≤6) (v : M.Num) :
    FieldValue M ss j n r (nv M k) v C ↔ v=value M C p k := by
  classical
  have h1:=nv_one F HV ss
  have h0 : nv M 0=M.zero:=rfl
  have hn : ∀ i k:Nat,i≠k→nv M i≠nv M k:=nv_ne F
  have hpar : ((r=M.zero∧v=M.zero)∨(r≠M.zero∧(r=leftRow M v∨r=rightRow M v)))↔v=p := by
    constructor
    · intro h
      apply parent_unique F HV ss r v p _ hp
      exact h.imp id And.right
    · intro he
      subst v
      rcases hp with h|h
      · exact Or.inl h
      · refine Or.inr ⟨?_,h⟩
        intro hr
        rcases h with h|h
        · exact F.B1 _ (h.symm.trans hr)
        · exact F.B1 _ (h.symm.trans hr)
  have hpa : ((r=M.zero∧v=M.zero)∨(r≠M.zero∧
      (r=suc M (M.add v v)∨r=suc M (suc M (M.add v v)))))↔v=p := hpar
  have hs : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
  rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [FieldValue,value,label,branch,lfield,rfield,start,finish,leftRow,rightRow,dbl,
      ←h0,←h1,hn,hpa]
  all_goals
    by_cases hr:r=M.zero <;> by_cases hb:C.b=M.one <;> simp [hr,hb,h0,h1] at *
  all_goals exact hpa
  
theorem coord_small (j J n N r : M.Num) (C : Coord M ss j n (suc M r))
    (hj : strict M j J) :
    CoordSmall M ss j n N (suc M J) (suc M r) C := by
  have hq : M.le j (suc M J) := le_suc F _ _ hj.1
  have hqC : M.le (suc M J) (cap M (suc M J) n N) :=
    le_trans F HV ss _ _ _ (F.B8 _ _) (le_trans F HV ss _ _ _ (F.B8 _ _) (F.B8 _ _))
  have hnC : M.le n (cap M (suc M J) n N) := by
    have h : M.le n (M.add (suc M J) n):=by rw [add_comm F HV ss];exact F.B8 _ _
    exact le_trans F HV ss _ _ _ h (le_trans F HV ss _ _ _ (F.B8 _ _) (F.B8 _ _))
  have hD : M.le C.d j := Eq.mp (congrArg (fun v=>M.le C.d v) C.exponent) (F.B8 _ _)
  have hH := coord_height_le F HV ss j n (suc M r) C
  have hA : M.le C.a n := by
    have h:=mul_le_of_pos_left F HV ss C.b C.a (cn_positive F HV ss _ _ C.height)
    rw [mul_comm F HV ss C.b C.a,C.product] at h
    exact h
  have hB:=coord_span_le F HV ss j n (suc M r) C
  exact ⟨le_trans F HV ss _ _ _ hD (le_trans F HV ss _ _ _ hq hqC),
    le_trans F HV ss _ _ _ hH (le_trans F HV ss _ _ _ hq hqC),
    le_trans F HV ss _ _ _ hA hnC,le_trans F HV ss _ _ _ hB hnC,
    le_trans F HV ss _ _ _ C.offset.1 (le_trans F HV ss _ _ _ hA hnC)⟩

theorem field_sem_exact (j J n N r : M.Num) (C : Coord M ss j n (suc M r))
    (hj : strict M j J) (p : M.Num) (hp : Par M r p) (k : Nat) (hk:k≤6) (v : M.Num) :
    FieldSem M ss j n N (suc M J) r (nv M k) v ↔ v=value M C p k := by
  classical
  constructor
  · rintro ⟨D,_,hd⟩
    have h:=(field_value_exact F HV ss j n r D p hp k hk v).mp hd
    obtain ⟨ha,ho,hd,hh,hb⟩:=coord_unique F HV ss j n (suc M r) C D
    rwa [show value M D p k=value M C p k from by
      cases k with
      | zero=>simp [value,label,hh]
      | succ k=>cases k with
        | zero=>simp [value,start,ho,hb]
        | succ k=>cases k with
          | zero=>simp [value,finish,ho,hb]
          | succ k=>cases k with
            | zero=>rfl
            | succ k=>cases k with
              | zero=>exact congrArg (fun b=>if b=M.one then M.zero else leftRow M r) hb.symm
              | succ k=>cases k with
                | zero=>exact congrArg (fun b=>if b=M.one then M.zero else rightRow M r) hb.symm
                | succ k=>exact congrArg (fun b=>if b=M.one then M.zero else M.one) hb.symm] at h
  · intro h
    exact ⟨C,coord_small F HV ss j J n N r C hj,
      (field_value_exact F HV ss j n r C p hp k hk v).mpr h⟩

#print axioms field_value_exact
#print axioms coord_small
#print axioms field_sem_exact
end
end ATG.PaperIPumpingHeapCoords1074
