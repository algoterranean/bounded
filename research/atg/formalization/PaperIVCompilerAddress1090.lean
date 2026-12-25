import PaperIVNativeCoordinate1089
import PaperIVCountingGateCode1088

/-! Actual streaming unary-address rewriter for strict-prior circuit
composition. All arithmetic in the worker is literal list traversal and
copying, and ticks count those operations; no natural-number oracle appears.
This isolates the nonlocal predecessor selection needed by typed layer
composition. -/
namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080
open ATG.PaperIVCounting1088

abbrev U := List Unit
def u (n : Nat) : U := List.replicate n ()
structure Run where
  value : U
  ticks : Nat

/-- Traverses one token on each tape simultaneously and stops at either end.
Returns residual input when the first token has been fully consumed. -/
def strip : U → U → Option U × Nat
  | [], b => (some b,1)
  | _::_, [] => (none,1)
  | _::as, _::bs => let (v,t):=strip as bs; (v,t+1)

theorem strip_u (m x : Nat) :
    (strip (u m) (u x)).1=(if m≤x then some (u (x-m)) else none) ∧
    (strip (u m) (u x)).2=min m x+1 := by
  induction m generalizing x with
  | zero=>simp [u,List.replicate_succ,strip]
  | succ m ih=>
    cases x with
    | zero=>simp [u,List.replicate_succ,strip]
    | succ x=>
      simpa [u,List.replicate_succ,strip,Nat.succ_le_succ_iff,Nat.succ_sub_succ_eq_sub,Nat.succ_min_succ] using ih x

/-- Copies actual address cells, ticking per input cell and final delimiter. -/
def copyU : U→Run
  | []=>⟨[],1⟩
  | _::as=>let r:=copyU as; ⟨()::r.value,r.ticks+1⟩

theorem copyU_exact (a:U) : (copyU a).value=a ∧ (copyU a).ticks=a.length+1 := by
  induction a with
  | nil=>simp [copyU]
  | cons x xs ih=>cases x; simp [copyU,ih]

/-- Each skip scans the actual address word including delimiter.
Index is a unary token, consumed one cell per skipped row. -/
def lookup : U→List U→Run
  | [], []=>⟨[],1⟩
  | [], a::_=>copyU a
  | _::_, []=>⟨[],1⟩
  | _::is,a::as=>let r:=lookup is as; ⟨r.value,r.ticks+a.length+1⟩

theorem lookup_exact (i:Nat) (xs:List U) (h:i<xs.length) :
    (lookup (u i) xs).value=xs[i] := by
  induction xs generalizing i with
  | nil=>simp at h
  | cons x xs ih=>
    cases i with
    | zero=>simp [u,lookup,(copyU_exact x).1]
    | succ i=>simpa [u,List.replicate_succ,lookup] using ih i (by simpa using h)

theorem lookup_cost (i:U) (xs:List U) (W:Nat) (h:∀ a∈xs,a.length≤W) :
    (lookup i xs).ticks≤(xs.length+1)*(W+1) := by
  induction xs generalizing i with
  | nil=>cases i <;> simp [lookup] <;> omega
  | cons x xs ih=>
    have hx:=h x (by simp)
    cases i with
    | nil=>simp [lookup,(copyU_exact x).2,Nat.add_mul]; omega
    | cons j js=>
      have hp:=ih js (fun a ha=>h a (by simp [ha]))
      simp only [lookup,List.length_cons,Nat.add_mul,Nat.one_mul] at hp ⊢
      omega

/-- Input addresses (x<m) select an existing output by unary-index scan;
    local gate addresses (x>=m) are shifted by the actual global prefix. -/
def rewrite (m pre : U) (args : List U) (x : U) : Run :=
  let r:=strip m x
  match r.1 with
  | none=>let q:=lookup x args; ⟨q.value,r.2+q.ticks⟩
  | some rest=>let a:=copyU pre
               let b:=copyU rest
               ⟨a.value++b.value,r.2+a.ticks+b.ticks⟩

def outputCode {n k:Nat} (o:Output n k) : Nat :=
  match o with
  | .inl i=>i.val
  | .inr j=>n+j.val

def argTokens {n m k:Nat} (f:Fin m→Output n k):List U :=
  List.ofFn (fun i=>u (outputCode (f i)))

theorem outputCode_bound {n k:Nat} (o:Output n k):outputCode o<n+k := by
  cases o <;> simp [outputCode] <;> omega

theorem rewrite_operand {n m k l:Nat} (arg:Fin m→Output n k) (j:Fin l)
    (a:Fin m⊕Fin j.val) :
    (rewrite (u m) (u (n+k)) (argTokens arg) (u (operandCode a))).value =
      u (operandCode (crossRewire arg j a)) := by
  cases a with
  | inl i=>
    have hn : ¬ (m ≤ i.val) := by omega
    simp only [rewrite,operandCode,(strip_u m i.val).1,if_neg hn]
    rw [lookup_exact i.val _ (by simp [argTokens])]
    simp only [argTokens,List.getElem_ofFn]
    cases h:arg i <;> simp [crossRewire,h,outputCode,operandCode]
  | inr i=>
    have hm:m≤m+i.val:=by omega
    simp only [rewrite,operandCode,(strip_u m (m+i.val)).1,if_pos hm]
    simp only [(copyU_exact _).1,Nat.add_sub_cancel_left,crossRewire,operandCode,u]
    rw [←List.replicate_add]
    congr 1
    omega

theorem rewrite_cost {n m k:Nat} (arg:Fin m→Output n k) (x:Nat) :
    (rewrite (u m) (u (n+k)) (argTokens arg) (u x)).ticks≤
      m+1+(m+1)*(n+k+1)+n+k+x+2 := by
  have hb : ∀ a∈argTokens arg,a.length≤n+k := by
    intro a ha
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
    simpa [u] using Nat.le_of_lt (outputCode_bound (arg i))
  have hl:=lookup_cost (u x) (argTokens arg) (n+k) hb
  have hl' : (lookup (u x) (argTokens arg)).ticks≤(m+1)*(n+k+1) := by simpa [argTokens] using hl
  have hs: min m x≤m := Nat.min_le_left _ _
  by_cases h:m≤x
  · simp only [rewrite,(strip_u m x).1,(strip_u m x).2,h,if_true,(copyU_exact _).2]
    simp [u]
    omega
  · simp only [rewrite,(strip_u m x).1,(strip_u m x).2,h,if_false]
    omega

end ATG.PaperIVCompiler1090
