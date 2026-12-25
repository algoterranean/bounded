import PaperIVCompilerAddress1090

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080 ATG.PaperIVCounting1088

abbrev UGate := Op U

def tokenGate {n i:Nat} (g:Op (Fin n⊕Fin i)):UGate :=
  mapOp (fun a=>u (operandCode a)) g

structure GateRun where
  gate : UGate
  ticks : Nat

/-- Actual finite tag dispatch: zero/one have no operands, copy/neg one,
    xor/and two. Each input operand is literally rewritten by its scan. -/
def rewriteGate (m pre:U) (args:List U) : UGate→GateRun
  | .zero=>⟨.zero,1⟩
  | .one=>⟨.one,1⟩
  | .copy a=>let r:=rewrite m pre args a; ⟨.copy r.value,r.ticks+1⟩
  | .neg a=>let r:=rewrite m pre args a; ⟨.neg r.value,r.ticks+1⟩
  | .xor a b=>let r:=rewrite m pre args a; let s:=rewrite m pre args b
              ⟨.xor r.value s.value,r.ticks+s.ticks+1⟩
  | .and a b=>let r:=rewrite m pre args a; let s:=rewrite m pre args b
              ⟨.and r.value s.value,r.ticks+s.ticks+1⟩

theorem rewriteGate_exact {n m k l:Nat} (arg:Fin m→Output n k) (j:Fin l)
    (g:Op (Fin m⊕Fin j.val)) :
    (rewriteGate (u m) (u (n+k)) (argTokens arg) (tokenGate g)).gate=
      tokenGate (mapOp (crossRewire arg j) g) := by
  cases g <;> simp [rewriteGate,tokenGate,mapOp,rewrite_operand]

def addressBudget (n m k L:Nat):Nat :=
  m+1+(m+1)*(n+k+1)+n+k+L+2

theorem rewriteGate_cost {n m k l:Nat} (arg:Fin m→Output n k) (j:Fin l)
    (g:Op (Fin m⊕Fin j.val)) :
    (rewriteGate (u m) (u (n+k)) (argTokens arg) (tokenGate g)).ticks≤
      2*addressBudget n m k (m+l)+1 := by
  have h (a:Fin m⊕Fin j.val) :
      (rewrite (u m) (u (n+k)) (argTokens arg) (u (operandCode a))).ticks≤
        addressBudget n m k (m+l) := by
    have h1:=rewrite_cost arg (operandCode a)
    have h2:=operandCode_bound a
    unfold addressBudget
    omega
  cases g with
  | zero=>simp [rewriteGate,tokenGate,mapOp]
  | one=>simp [rewriteGate,tokenGate,mapOp]
  | copy a=>have ha:=h a; simp [rewriteGate,tokenGate,mapOp]; omega
  | neg a=>have ha:=h a; simp [rewriteGate,tokenGate,mapOp]; omega
  | xor a b=>have ha:=h a; have hb:=h b; simp [rewriteGate,tokenGate,mapOp]; omega
  | and a b=>have ha:=h a; have hb:=h b; simp [rewriteGate,tokenGate,mapOp]; omega

def gateRows {n k:Nat} (G:Program n k):List UGate := List.ofFn (fun i=>tokenGate (G i))

structure BlockRun where
  rows : List UGate
  ticks : Nat

/-- One left-to-right scan of the actual source block. -/
def rewriteBlock (m pre:U) (args:List U) : List UGate→BlockRun
  | []=>⟨[],1⟩
  | g::gs=>let r:=rewriteGate m pre args g
           let z:=rewriteBlock m pre args gs
           ⟨r.gate::z.rows,r.ticks+z.ticks⟩

theorem block_rows (m pre:U) (args:List U) (rows:List UGate) :
    (rewriteBlock m pre args rows).rows=rows.map (fun g=>(rewriteGate m pre args g).gate) := by
  induction rows with
  | nil=>rfl
  | cons g gs ih=>simp [rewriteBlock,ih]

theorem block_cost (m pre:U) (args:List U) (rows:List UGate) (B:Nat)
    (h:∀ g∈rows,(rewriteGate m pre args g).ticks≤B) :
    (rewriteBlock m pre args rows).ticks≤rows.length*B+1 := by
  induction rows with
  | nil=>simp [rewriteBlock]
  | cons g gs ih=>
    have h1:=h g (by simp)
    have h2:=ih (fun a ha=>h a (by simp [ha]))
    simp only [rewriteBlock,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem emitted_block_exact {n m k l:Nat} (H:Program m l) (arg:Fin m→Output n k) :
    (rewriteBlock (u m) (u (n+k)) (argTokens arg) (gateRows H)).rows=
      List.ofFn (fun j:Fin l=>tokenGate (mapOp (crossRewire arg j) (H j))) := by
  rw [block_rows,gateRows,List.map_ofFn]
  congr
  funext j
  exact rewriteGate_exact arg j (H j)

theorem emitted_block_cost {n m k l:Nat} (H:Program m l) (arg:Fin m→Output n k) :
    (rewriteBlock (u m) (u (n+k)) (argTokens arg) (gateRows H)).ticks≤
      l*(2*addressBudget n m k (m+l)+1)+1 := by
  have h:=block_cost (u m) (u (n+k)) (argTokens arg) (gateRows H)
    (2*addressBudget n m k (m+l)+1) (by
      intro g hg
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hg
      exact rewriteGate_cost arg i (H i))
  simpa [gateRows] using h

theorem old_new_rows {n m k l:Nat} (G:Program n k) (H:Program m l) (arg:Fin m→Output n k) :
    gateRows (crossAppend G H arg)=gateRows G++
      (rewriteBlock (u m) (u (n+k)) (argTokens arg) (gateRows H)).rows := by
  rw [emitted_block_exact]
  simp only [gateRows,List.ofFn_add]
  congr 1
  · congr; funext i
    change tokenGate (crossAppend G H arg (Fin.castAdd l i)) = tokenGate (G i)
    simp [crossAppend,Fin.addCases_left]
  · congr; funext j
    simp [crossAppend,Fin.addCases_right]

end ATG.PaperIVCompiler1090
