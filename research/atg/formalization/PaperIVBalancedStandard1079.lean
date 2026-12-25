import PaperIVBalancedEncoding1079

/-! Standard semantics of the actual coefficient and chart-vector words.
This ties C1078's finite homogeneous systems to the variable-dimension
old-language row verifier used by the V0 lifting theorem. -/
namespace ATG.PaperIVBalanced1079
open ATG.TwoSorted
open PaperI.NativeFormula
open PaperIVBalanced1077 SparsePLSPoint

def env (n m : Nat) : NEnv listModel := fun i=>if i=0 then n else m
def strings (I Z : List Bool) : SEnv listModel := fun i=>if i=0 then I else Z

theorem slot_std {n m : Nat} (R : System (Fin (n+1)) m) (x : Fin (n+1)→Bool)
    (k : Fin m) (t : Fin 3) :
    SlotTruth listModel false n k.val t.val (coefficientWord R) (vectorWord x) ↔
       qvalue x (R k t)=true := by
  unfold SlotTruth
  change (∃ i : Nat,i≤n ∧ ∃ j : Nat,j≤n ∧
    (coefficientWord R).getD (((3*k.val+t.val)*(n+1)+i)*(n+1)+j) false=true ∧
      ((vectorWord x).getD i false=true ∧ (vectorWord x).getD j false=true)) ↔ _
  rw [Nat.mul_comm 3 k.val]
  change (∃ i : Nat,i≤n ∧ ∃ j : Nat,j≤n ∧ (coefficientWord R).getD (code (n+1) k.val t.val i j) false=true ∧ ((vectorWord x).getD i false=true ∧ (vectorWord x).getD j false=true)) ↔ _
  constructor
  · rintro ⟨i,hi,j,hj,hcode,ha,hb⟩
    let a:Fin (n+1):=⟨i,by omega⟩
    let b:Fin (n+1):=⟨j,by omega⟩
    have hR:=(coefficientWord_exact R k t a b).mp hcode
    rw [hR,qvalue]
    have ha' : x a=true := (vectorWord_exact x a).symm.trans ha
    have hb' : x b=true := (vectorWord_exact x b).symm.trans hb
    rw [ha',hb']
    rfl
  · intro hx
    cases h : R k t with
    | none => simp [h,qvalue] at hx
    | some e =>
      rcases e with ⟨a,b⟩
      rw [h,qvalue] at hx
      have hbits : x a=true ∧ x b=true := by simpa [mulF] using hx
      exact ⟨a.val,by omega,b.val,by omega,(coefficientWord_exact R k t a b).mpr h,
        (vectorWord_exact x a).trans hbits.1,(vectorWord_exact x b).trans hbits.2⟩

theorem xor_std (a b : Bool) : Xor (a=true) (b=true) ↔ addF a b=true := by
  cases a <;> cases b <;> simp [Xor,addF]

theorem row_std {n m : Nat} (R : System (Fin (n+1)) m) (x : Fin (n+1)→Bool) (k : Fin m) :
    RowTruth listModel false n k.val (coefficientWord R) (vectorWord x) ↔
      srcValue R x k=true := by
  unfold RowTruth srcValue eval3
  rw [show SlotTruth listModel false n k.val listModel.zero (coefficientWord R) (vectorWord x)
      ↔ qvalue x (R k 0)=true from slot_std R x k 0,
    show SlotTruth listModel false n k.val listModel.one (coefficientWord R) (vectorWord x)
      ↔ qvalue x (R k 1)=true from slot_std R x k 1,
    show SlotTruth listModel false n k.val (ATGPaperIIIV0Arith.nv listModel 2) (coefficientWord R) (vectorWord x)
      ↔ qvalue x (R k 2)=true from slot_std R x k 2,
    xor_std,xor_std]

theorem checks_std {n m : Nat} (R : System (Fin (n+1)) m) (x : Fin (n+1)→Bool) :
    Eval listModel (env n m) (strings (coefficientWord R) (vectorWord x)) (rowChecks false) ↔
      ∀ k,srcValue R x k=false := by
  rw [rowChecks_semantics]
  change (∀ k : Nat,k≤m→(k≤m ∧ k≠m)→
    ¬RowTruth listModel false n k (coefficientWord R) (vectorWord x)) ↔ _
  constructor
  · intro h k
    have hn:=h k.val (by omega) ⟨by omega,by omega⟩
    have hb : ¬srcValue R x k=true := fun ht=>hn ((row_std R x k).mpr ht)
    cases he : srcValue R x k <;> simp_all
  · intro h k hk hstrict ht
    let i:Fin m:=⟨k,by omega⟩
    have hT:=(row_std R x i).mp ht
    rw [h i] at hT
    contradiction

theorem vector_layout_std {n : Nat} (x : Fin (n+1)→Bool) (I : List Bool) :
    Eval listModel (env n 0) (strings I (vectorWord x)) vectorLayout ↔ x 0=true := by
  rw [vectorLayout_semantics]
  change ( (vectorWord x).length≤n+2 ∧ (vectorWord x).getD (n+1) false=true ∧
    (vectorWord x).getD 0 false=true) ↔ _
  rw [vectorWord_marker,show (vectorWord x).getD 0 false=x 0 from vectorWord_exact x 0]
  simp [vectorWord]

end ATG.PaperIVBalanced1079
