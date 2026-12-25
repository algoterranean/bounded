import GrammarVPVLiteralAxioms

/-! All seventeen CN Def. 8.2 fixed base matrices, now entirely
in the literal intrinsic source syntax, including formed pd/fSE. -/
namespace ATG.GrammarVPVLiteralBase
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormation ATG.GrammarVPVLanguage ATG.GrammarVPVFormedPower
open ATG.GrammarVPVLiteralAxioms ATG.GrammarVPVFormedRow
open ATG.GrammarVPVBase ATG.NonstandardStrings ATG.CanonicalStrings
noncomputable section

abbrev Ctx := ATG.GrammarVPVBase.Ctx
def cx : CTerm 4 Ctx Ty.num := .var 0
def cy : CTerm 4 Ctx Ty.num := .var 1
def cX : CTerm 4 Ctx Ty.str := .var 2
def cY : CTerm 4 Ctx Ty.str := .var 3
def csuc {k : Nat} {ctx : Fin k→Ty} (a : CTerm k ctx Ty.num) := cplus a oT
def cfSE {k : Nat} {ctx : Fin k→Ty} (X Y : CTerm k ctx Ty.str) : CTerm k ctx Ty.num :=
  .app .fSE ![X,Y]

def C_B1 : CMatrix 4 Ctx := cneg (.equal (csuc cx) zT)
def C_B2 : CMatrix 4 Ctx := .impl (.equal (csuc cx) (csuc cy)) (.equal cx cy)
def C_B3 : CMatrix 4 Ctx := .equal (cplus cx zT) cx
def C_B4 : CMatrix 4 Ctx := .equal (cplus cx (csuc cy)) (csuc (cplus cx cy))
def C_B5 : CMatrix 4 Ctx := .equal (cmul cx zT) zT
def C_B6 : CMatrix 4 Ctx := .equal (cmul cx (csuc cy)) (cplus (cmul cx cy) cx)
def C_B7 : CMatrix 4 Ctx := .impl (cand (.le cx cy) (.le cy cx)) (.equal cx cy)
def C_B8 : CMatrix 4 Ctx := .le cx (cplus cx cy)
def C_B9 : CMatrix 4 Ctx := .le zT cx
def C_B10 : CMatrix 4 Ctx := cor (.le cx cy) (.le cy cx)
def C_B11 : CMatrix 4 Ctx := ciff (.le cx cy) (clt cx (csuc cy))
def C_B12a : CMatrix 4 Ctx := .equal (cpd zT) zT
def C_B12b : CMatrix 4 Ctx := .impl (cneg (.equal cx zT)) (.equal (csuc (cpd cx)) cx)
def C_L1 : CMatrix 4 Ctx := .impl (.bit cx cX) (clt cx (clen cX))
def C_L2 : CMatrix 4 Ctx := .impl (.equal (csuc cx) (clen cX)) (.bit cx cX)
def C_FSE : CMatrix 4 Ctx :=
  cand (.le (cfSE cX cY) (clen cX))
    (cand (.impl (clt (cfSE cX cY) (clen cX))
      (cneg (ciff (.bit (cfSE cX cY) cX) (.bit (cfSE cX cY) cY))))
      (.impl (clt cx (cfSE cX cY)) (ciff (.bit cx cX) (.bit cx cY))))
def C_SE : CMatrix 4 Ctx := .impl (cand (.equal (clen cX) (clen cY)) (.equal (cfSE cX cY) (clen cX))) (.equal cX cY)

def literalBasic : List (CMatrix 4 Ctx) :=
  [C_B1,C_B2,C_B3,C_B4,C_B5,C_B6,C_B7,C_B8,C_B9,C_B10,C_B11,C_B12a,C_B12b,C_L1,C_L2,C_FSE,C_SE]

theorem literalBasic_std (p : CMatrix 4 Ctx) (hp : p∈literalBasic) (v : Env Ctx) :
    satisfies v (realizeMatrix p) := by
  simp only [literalBasic,List.mem_cons,List.mem_nil_iff,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change ¬(show Nat from v 0)+1=0;omega
  · change (show Nat from v 0)+1=(show Nat from v 1)+1→(show Nat from v 0)=(show Nat from v 1);omega
  · rfl
  · rfl
  · rfl
  · rfl
  · simp only [C_B7,realizeMatrix,satisfies]
    rw [sat_and]
    simp only [realizeMatrix,eval_le]
    exact fun h=>Nat.le_antisymm h.1 h.2
  · simp only [C_B8,realizeMatrix,eval_le]
    exact Nat.le_add_right _ _
  · simp only [C_B9,realizeMatrix,eval_le]
    exact Nat.zero_le _
  · rw [C_B10,sat_cor]
    simp only [realizeMatrix,eval_le]
    exact Nat.le_total _ _
  · rw [C_B11,sat_ciff,sat_lt]
    simp only [realizeMatrix,eval_le]
    change ((show Nat from v 0)≤(show Nat from v 1)) ↔ (show Nat from v 0)<(show Nat from v 1)+1
    omega
  · rfl
  · change (show Nat from v 0)≠0→(show Nat from v 0)-1+1=(show Nat from v 0);omega
  · simp only [C_L1,realizeMatrix,satisfies,eval_bit]
    rw [sat_lt]
    exact rawBit_lt
  · simp only [C_L2,realizeMatrix,satisfies,eval_bit]
    change (show Nat from v 0)+1=(v 2).val.length→ rawBit (v 0) (v 2).val
    intro h
    have hn : (v 2).val≠[] := by intro he;simp [he] at h
    have hh:=last_bit_of_canon (v 2).val (v 2).property hn
    have he : (v 2).val.length-1=(show Nat from v 0) := by omega
    rwa [he] at hh
  · rw [C_FSE,sat_and,sat_and]
    refine ⟨?_,?_,?_⟩
    · simp only [realizeMatrix,eval_le]
      exact (eq540 (v 2) (v 3) (v 0)).1
    · simp only [realizeMatrix,satisfies]
      rw [sat_lt,sat_neg,sat_ciff]
      simp only [realizeMatrix,eval_bit]
      exact (eq540 (v 2) (v 3) (v 0)).2.1
    · simp only [realizeMatrix,satisfies]
      rw [sat_lt,sat_ciff]
      simp only [realizeMatrix,eval_bit]
      exact (eq540 (v 2) (v 3) (v 0)).2.2
  · simp only [C_SE,realizeMatrix,satisfies]
    rw [sat_and]
    simp only [realizeMatrix,satisfies]
    exact fun h=>eq541 (v 2) (v 3) h.1 h.2

#print axioms literalBasic_std
end
end ATG.GrammarVPVLiteralBase
