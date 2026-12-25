import PaperIHardPathCNF
import GuardedSubpowerScope

/-! Literal pure bounded-number extraction of the path witness from the
supplied packed search history. Every coefficient is the original
physical row layout; the terminal marker forces exact marked width. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.DynamicProof
open ATGPaperIIIV0Arith
open ATG.StandardV0
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
noncomputable section

def pathMarker (N k : E) : E := mul (succ k) N

/-- Free numbers after bit index: q,b,n,T,h,N,k,pathBase; string zero
is the actual packed trace. No hidden computed path primitive. -/
def pathExtractFormula : Formula :=
  let x:=free 0
  let q:=free 1
  let b:=free 2
  let n:=free 3
  let T:=free 4
  let h:=free 5
  let N:=free 6
  let k:=free 7
  let base:=free 8
  let marker:=pathMarker N k
  let stride:=add (add (add q (numeral 2)) (add n (numeral 2))) (mul (numeral 8) (succ T))
  (PaperI.NativeFormula.or (eq x marker)
    (existsN k fun j=>existsN N fun v=>PaperI.NativeFormula.and (lt v N)
      (PaperI.NativeFormula.and (eq x (add (mul j N) v))
        (bit (add (add (mul (add q (numeral 2)) b)
          (mul (add (add h (numeral 2)) j) stride))
          (add base (add (mul j N) v))) 0)))) 0

def pathExtractBound : NTerm := (succ (pathMarker (free 5) (free 6))) 0

def pathExtractEnv (L : Layout) (F : Bits) (T : Nat) : NEnv listModel :=
  fun i=>([L.q,width L.q,F.length,T,L.h,L.N,L.k,pathBase L] : List Nat).getD i 0

theorem pathExtract_standard (L : Layout) (F W : Bits) (T x : Nat) :
    Eval listModel (push x (pathExtractEnv L F T)) (fun _=>W) pathExtractFormula ↔
      x=pathWidth L ∨ ∃ j≤L.k,∃ v<L.N,x=pathIndex L j v ∧ pathRead L F W T j v=true := by
  simp [pathExtractFormula,pathMarker,pathExtractEnv,PaperI.NativeFormula.or,PaperI.NativeFormula.and,
    existsN,eq,lt,add,mul,succ,PaperI.NativeFormula.one,free,numeral,bit,Eval,evalTerm,push,listModel,eval_natTerm_expanded,
    pathWidth,pathIndex,pathRead,rowBaseN,pathState,tapes,bitAt,Nat.lt_iff_le_and_ne,
    Nat.add_assoc,Nat.mul_add]
  constructor <;> intro h
  · rcases h with h|⟨j,hj,v,hv,hn,he,hbit⟩
    · exact Or.inl h
    · exact Or.inr ⟨j,hj,v,hn,he,by convert hbit using 1 <;> ring⟩
  · rcases h with h|⟨j,hj,v,hn,he,hbit⟩
    · exact Or.inl h
    · exact Or.inr ⟨j,hj,v,hn.1,hn,he,by convert hbit using 1 <;> ring⟩

/-- Bounded comprehension exists on this exact syntax in every V0 model.
The result has the exact marked width because the marker is one. -/
theorem pathExtract_represented (M : Model) (HV : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) :
    ∃ A : M.Str,
      M.length A=evalTerm M n s pathExtractBound ∧
      ∀ j,strict M j (M.length A)→(M.bit j A↔Eval M (push j n) s pathExtractFormula) := by
  let F:=basic_facts M HV s
  let m:=evalTerm M n s ((pathMarker (free 5) (free 6)) 0)
  have he : evalTerm M n s pathExtractBound=suc M m := rfl
  obtain ⟨A,hlen,hbit⟩ := (V0.comp_semantics M pathExtractFormula pathExtractBound n s).mp
    (HV _ (V0.Axiom.compOf _ _) n s)
  have hm : Eval M (push m n) s pathExtractFormula := by
    unfold pathExtractFormula PaperI.NativeFormula.or
    apply Or.inl
    rfl
  have hle : strict M m (evalTerm M n s pathExtractBound) := by
    rw [he];exact (F.B11 m m).mp (le_refl F m)
  have hb := (hbit m hle).mpr hm
  have hl := F.B7 _ _ hlen (he.symm ▸ suc_le_of_strict F m (M.length A) (F.L1 m A hb))
  exact ⟨A,hl,fun j hj=>hbit j (hl ▸ hj)⟩

#print axioms pathExtract_standard
#print axioms pathExtract_represented
end
end PaperI.HardNative
