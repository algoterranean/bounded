import PaperIIIGraphFlowCounts
import PaperIIIGraphKonigCountermodel
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def band (M : Model) (m u i : M.Num) : M.Num := M.add (M.mul u (suc M m)) i
def countBit (M : Model) (m u i a : M.Num) (C : M.Str) : Prop :=
  row M (suc M m) (band M m u i) a C
def edgeBit (M : Model) (m u v : M.Num) (E : M.Str) (incoming : Bool) : Prop :=
  if incoming then row M m v u E else row M m u v E

def CountTable (M : Model) (m : M.Num) (E C : M.Str) (incoming : Bool) : Prop :=
  M.le (M.length C) (M.mul (M.mul m (suc M m)) (suc M m))∧
  ∀ u,strict M u m→
    countBit M m u M.zero M.zero C∧
    (∀ i,M.le i m→OneHot M (suc M m) (band M m u i) C)∧
    (∀ i a,M.le i m→strict M a (suc M m)→ countBit M m u i a C→M.le a i)∧
    ∀ i a b,strict M i m→strict M a (suc M m)→strict M b (suc M m)→
      countBit M m u i a C→ countBit M m u (suc M i) b C→
      (edgeBit M m u i E incoming→b=suc M a)∧(¬edgeBit M m u i E incoming→b=a)

def bandF (m u i : E) : E := addr (succ m) u i
def countBitF (m u i a : E) (C : Nat) : P := atRow (succ m) (bandF m u i) a C
def edgeBitF (m u v : E) (G : Nat) (incoming : Bool) : P :=
  if incoming then atRow m v u G else atRow m u v G

def countTableF (m : E) (G C : Nat) (incoming : Bool) : P :=
  PaperI.NativeFormula.and (le (len C) (mul (mul m (succ m)) (succ m)))
    (all m fun u=>imp (lt u m) (PaperI.NativeFormula.and (countBitF m u zero zero C)
      (PaperI.NativeFormula.and (all m fun i=>oneHotF (succ m) (bandF m u i) C)
        (PaperI.NativeFormula.and
          (all m fun i=>all (succ m) fun a=>imp (lt a (succ m)) (imp (countBitF m u i a C) (le a i)))
          (all m fun i=>all (succ m) fun a=>all (succ m) fun b=>imp (lt i m) (imp (lt a (succ m)) (imp (lt b (succ m))
            (imp (countBitF m u i a C) (imp (countBitF m u (succ i) b C)
              (PaperI.NativeFormula.and
                (imp (edgeBitF m u i G incoming) (eq b (succ a)))
                (imp (PaperI.NativeFormula.not (edgeBitF m u i G incoming)) (eq b a))))))))))))

def sliceCountFormula : Formula := countBitF (free 2) (free 3) (free 0) (free 1) 0 0
def sliceEdgeFormula (incoming : Bool) : Formula := edgeBitF (free 1) (free 2) (free 0) 0 incoming 0

theorem slice_count_sem (M : Model) (m u i a : M.Num) (C : M.Str) :
    Eval M (rectEnv i a (pairEnv m u)) (fun _=>C) sliceCountFormula↔countBit M m u i a C := Iff.rfl

theorem slice_edge_sem (M : Model) (m u i : M.Num) (E : M.Str) (incoming : Bool) :
    Eval M (push i (pairEnv m u)) (fun _=>E) (sliceEdgeFormula incoming)↔edgeBit M m u i E incoming := by
  cases incoming <;> rfl

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem count_table_slice {m u : M.Num} {E C : M.Str} {incoming : Bool}
    (H:CountTable M m E C incoming) (hu:strict M u m) :
    ∃ X Y : M.Str,CountRows M m X Y∧
      (∀ i,strict M i m→(M.bit i X↔edgeBit M m u i E incoming))∧
      ∀ i a,M.le i m→strict M a (suc M m)→(row M (suc M m) i a Y↔countBit M m u i a C) := by
  obtain ⟨X,hX,hBits⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B (sliceEdgeFormula incoming)
    (pairEnv m u) (fun _=>E) m
  obtain ⟨Y,hY,hRows⟩:=rect_emit F B S (suc M m) (suc M m) (pairEnv m u) (fun _=>C) sliceCountFormula
  have hXeq:∀ i,strict M i m→(M.bit i X↔edgeBit M m u i E incoming):=
    fun i hi=>(hBits _ hi).trans (slice_edge_sem _ _ _ _ _ _)
  have hYeq:∀ i a,M.le i m→strict M a (suc M m)→(row M (suc M m) i a Y↔countBit M m u i a C):=
    fun i a hi ha=>(hRows _ _ ((F.B11 _ _).mp hi) ha).trans (slice_count_sem _ _ _ _ _ _)
  obtain ⟨h0,hOH,hBound,hStep⟩:=H.2 u hu
  refine ⟨X,Y,⟨hY,(hYeq _ _ (F.B9 _) ⟨F.B9 _,(F.B1 _).symm⟩).mpr h0,?_,?_,?_⟩,hXeq,hYeq⟩
  · intro i hi
    obtain ⟨a,ha,hA,hU⟩:=hOH i hi
    exact ⟨a,ha,(hYeq _ _ hi ha).mpr hA,fun b hb hB=>hU _ hb ((hYeq _ _ hi hb).mp hB)⟩
  · intro i a hi ha hA
    exact hBound _ _ hi ha ((hYeq _ _ hi ha).mp hA)
  · intro i a b hi ha hb hA hB
    have h:=hStep _ _ _ hi ha hb ((hYeq _ _ hi.1 ha).mp hA) ((hYeq _ _ (suc_le_of_strict F _ _ hi) hb).mp hB)
    exact ⟨fun hX=>h.1 ((hXeq _ hi).mp hX),fun hX=>h.2 (fun hE=>hX ((hXeq _ hi).mpr hE))⟩

theorem flow_count_exists {m u : M.Num} {E C : M.Str} {incoming : Bool}
    (H:CountTable M m E C incoming) (hu:strict M u m) :
    ∃ a,M.le a m∧countBit M m u m a C := by
  obtain ⟨a,ha,hA,_⟩:=(H.2 u hu).2.1 m (le_refl F _)
  exact ⟨a,(F.B11 _ _).mpr ha,hA⟩

theorem flow_count_positive_iff {m u a : M.Num} {E C : M.Str} {incoming : Bool}
    (H:CountTable M m E C incoming) (hu:strict M u m) (ha:M.le a m) (hA:countBit M m u m a C) :
    strict M M.zero a↔∃ v,strict M v m∧edgeBit M m u v E incoming := by
  obtain ⟨X,Y,hY,hXeq,hYeq⟩:=count_table_slice F B S H hu
  have hC:CountAt M m m a Y:=⟨(F.B11 _ _).mp ha,(hYeq _ _ (le_refl F _) ((F.B11 _ _).mp ha)).mpr hA⟩
  rw [supplied_count_positive_iff F B S hY (le_refl F _) hC]
  constructor
  · rintro ⟨v,hv,hV⟩;exact ⟨v,hv,(hXeq _ hv).mp hV⟩
  · rintro ⟨v,hv,hV⟩;exact ⟨v,hv,(hXeq _ hv).mpr hV⟩

#print axioms slice_count_sem
#print axioms slice_edge_sem
#print axioms count_table_slice
#print axioms flow_count_exists
#print axioms flow_count_positive_iff
end
end PaperIII.GraphCert
