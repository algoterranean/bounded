import PaperIVCompilerGatePack1090

/-! Literal unary-token expression-to-gate compiler. The recursive
workers construct the raw operands and rows themselves, rather than
reading an already compiled typed gate network. -/
namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080
open ATG.PaperIVVerifier1088 ATG.PaperIVCounting1088

structure RawSingle where
  count:U
  rows:List UGate
  out:U

def rawSingle {n:Nat} (C:Compiled n):RawSingle :=
  ⟨u C.gates,gateRows C.G,u (outputCode C.out)⟩

structure SingleRun where
  result:RawSingle
  ticks:Nat

theorem u_append (a b:Nat):u a++u b=u (a+b):=by simp only [u,←List.replicate_add]

/-- Explicit unary input-address enumeration, preserving raw row order. -/
def enumerate : U → U → List U
  | [], _=>[]
  | _::xs,i=>i::enumerate xs (()::i)

theorem enumerate_exact (n i:Nat) :
    enumerate (u n) (u i)=List.ofFn (fun j:Fin n=>u (i+j.val)) := by
  induction n generalizing i with
  | zero=>simp [u,enumerate]
  | succ n ih=>
    simp only [u,List.replicate_succ,enumerate,List.ofFn_succ]
    change u i::enumerate (u n) (u (i+1))=u (i+0)::_
    rw [ih]
    congr 1
    congr 1
    funext j
    congr 1
    simp
    omega

def idTokens (n:U):List U := enumerate n []

theorem idTokens_exact (n k:Nat) :
    idTokens (u n)=argTokens (fun i:Fin n=>(.inl i:Output n k)) := by
  change enumerate (u n) (u 0)=_
  rw [enumerate_exact]
  simp [argTokens,outputCode]

theorem append_cross_eq {n k l:Nat} (G:Program n k) (H:Program n l) :
    appendProgram G H Sum.inl=crossAppend G H Sum.inl := by
  rfl

theorem token_snoc {n k:Nat} (G:Program n k) (g:Op (Output n k)) :
    gateRows (snocProgram G g)=gateRows G++[tokenGate g] := by
  simp only [gateRows,List.ofFn_add,List.ofFn_succ,List.ofFn_zero,List.nil_append]
  congr 1
  · congr; funext i
    change tokenGate (snocProgram G g (Fin.castAdd 1 i))=tokenGate (G i)
    simp [snocProgram,Fin.addCases_left]
  · change [tokenGate (snocProgram G g (Fin.natAdd k (0:Fin 1)))]=[tokenGate g]
    rw [snocProgram,Fin.addCases_right]
    cases g with
    | zero=>rfl
    | one=>rfl
    | copy a=>cases a <;> rfl
    | neg a=>cases a <;> rfl
    | xor a b=>cases a <;> cases b <;> rfl
    | and a b=>cases a <;> cases b <;> rfl

/-- Last appended output is physical token n+old gate count.
    Reading or copying the old block is charged conservatively. -/
def snocRaw (n:U) (A:RawSingle) (g:UGate):SingleRun :=
  ⟨⟨()::A.count,A.rows++[g],n++A.count⟩,
    rowsCells A.rows+gateCells g+n.length+2*A.count.length+3⟩

theorem snocRaw_exact {n:Nat} (A:Compiled n) (g:Op (Output n A.gates)) :
    (snocRaw (u n) (rawSingle A) (tokenGate g)).result=rawSingle (appendGate A g) := by
  simp only [snocRaw,rawSingle,appendGate,token_snoc,u_append,lastOutput,outputCode,Fin.val_natAdd,Fin.val_zero,Nat.add_zero]
  rfl

def joinRaw (n:U) (A B:RawSingle):RawSingle × U × Nat :=
  let pre:=n++A.count
  let args:=idTokens n
  let g:=rewriteBlock n pre args B.rows
  let b:=rewrite n pre args B.out
  (⟨A.count++B.count,A.rows++g.rows,A.out⟩,b.value,
    g.ticks+b.ticks+rowsCells A.rows+n.length*(n.length+2)+1+2*n.length+2*A.count.length+B.count.length+4)

theorem output_old_token {n k l:Nat} (a:Output n k):
    outputCode (oldOutput l a)=outputCode a := by cases a <;> rfl

theorem joinRaw_exact {n:Nat} (A B:Compiled n) :
    (joinRaw (u n) (rawSingle A) (rawSingle B)).1=rawSingle (join A B) ∧
    (joinRaw (u n) (rawSingle A) (rawSingle B)).2.1=u (outputCode (rightWire A B)) := by
  simp only [joinRaw,rawSingle,u_append,idTokens_exact n A.gates,join,append_cross_eq,output_old_token]
  rw [←old_new_rows, rewrite_output]
  constructor
  · rfl
  · cases h:B.out <;> simp [rightWire,newOutput,crossOutput,h,outputCode,oldOutput]

/-- Construction of leaf, NOT and AND. OR is compiled by the same four
    gates (NOT A, NOT B, AND, NOT) as the typed compiler. -/
def rawConst (n:U) (b:Bool):SingleRun :=
  ⟨⟨u 1,[if b then .one else .zero],n⟩,n.length+3⟩
def rawVar (i:U):SingleRun := ⟨⟨[],[],i⟩,i.length+1⟩
def rawNeg (n:U) (A:SingleRun):SingleRun :=
  let r:=snocRaw n A.result (.neg A.result.out)
  ⟨r.result,A.ticks+r.ticks⟩
def rawAnd (n:U) (A B:SingleRun):SingleRun :=
  let j:=joinRaw n A.result B.result
  let r:=snocRaw n j.1 (.and j.1.out j.2.1)
  ⟨r.result,A.ticks+B.ticks+j.2.2+r.ticks⟩
def rawOr (n:U) (A B:SingleRun):SingleRun :=
  rawNeg n (rawAnd n (rawNeg n A) (rawNeg n B))

theorem rawConst_exact (n:Nat) (b:Bool) :
    (rawConst (u n) b).result=rawSingle (constCompiled n b) := by
  cases b <;> rfl

theorem rawVar_exact {n:Nat} (i:Fin n) :
    (rawVar (u i.val)).result=rawSingle (varCompiled i) := by
  simp [rawVar,rawSingle,varCompiled,emptyProgram,gateRows,u,outputCode]

theorem rawNeg_exact {n:Nat} (A:Compiled n) (r:SingleRun) (h:r.result=rawSingle A) :
    (rawNeg (u n) r).result=rawSingle (negCompiled A) := by
  simp only [rawNeg,h]
  exact snocRaw_exact A (.neg A.out)

theorem rawAnd_exact {n:Nat} (A B:Compiled n) (r s:SingleRun)
    (hr:r.result=rawSingle A) (hs:s.result=rawSingle B) :
    (rawAnd (u n) r s).result=rawSingle (andCompiled A B) := by
  simp only [rawAnd,hr,hs,(joinRaw_exact A B).1,(joinRaw_exact A B).2]
  change (snocRaw (u n) (rawSingle (join A B)) (.and (u (outputCode (join A B).out)) (u (outputCode (rightWire A B))))).result=_
  exact snocRaw_exact (join A B) (.and (leftWire A B) (rightWire A B))

def compileRaw (n:U) : Expr U→SingleRun
  | .constant b=>rawConst n b
  | .var i=>rawVar i
  | .neg f=>rawNeg n (compileRaw n f)
  | .and f g=>rawAnd n (compileRaw n f) (compileRaw n g)
  | .or f g=>rawOr n (compileRaw n f) (compileRaw n g)

theorem compileRaw_exact {n:Nat} (e:Expr (Fin n)) :
    (compileRaw (u n) (renameExpr (fun i:Fin n=>u i.val) e)).result=rawSingle (compile e) := by
  induction e with
  | constant b=>exact rawConst_exact n b
  | var i=>exact rawVar_exact i
  | neg e ih=>exact rawNeg_exact (compile e) _ ih
  | and a b ha hb=>exact rawAnd_exact (compile a) (compile b) _ _ ha hb
  | or a b ha hb=>
    exact rawNeg_exact _ _ (rawAnd_exact _ _ _ _ (rawNeg_exact _ _ ha) (rawNeg_exact _ _ hb))

end ATG.PaperIVCompiler1090
