import PaperIVCompilerBlock1090

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080 ATG.PaperIVCounting1088
open ATG.PaperIVVerifier1088 PNP.TM PNP.Strings

theorem rewrite_output {n m k l:Nat} (arg:Fin m→Output n k) (o:Output m l) :
    (rewrite (u m) (u (n+k)) (argTokens arg) (u (outputCode o))).value=
      u (outputCode (crossOutput arg o)) := by
  cases o with
  | inl i=>
    have hn : ¬ (m ≤ i.val) := by omega
    simp only [rewrite,outputCode,(strip_u m i.val).1,if_neg hn]
    rw [lookup_exact i.val _ (by simp [argTokens])]
    simp only [argTokens,List.getElem_ofFn]
    cases h:arg i <;> simp [crossOutput,oldOutput,h,outputCode]
  | inr i=>
    have hm : m≤m+i.val := by omega
    simp only [rewrite,outputCode,(strip_u m (m+i.val)).1,if_pos hm]
    simp only [(copyU_exact _).1,Nat.add_sub_cancel_left,crossOutput,outputCode,u,Fin.val_natAdd]
    rw [←List.replicate_add]
    congr 1
    omega

structure OutsRun where
  outs : List U
  ticks : Nat

def rewriteOuts (m pre:U) (arg:List U) : List U→OutsRun
  | []=>⟨[],1⟩
  | o::os=>let r:=rewrite m pre arg o
           let z:=rewriteOuts m pre arg os
           ⟨r.value::z.outs,r.ticks+z.ticks+1⟩

theorem rewriteOuts_exact (m pre:U) (arg:List U) (os:List U) :
    (rewriteOuts m pre arg os).outs=os.map (fun x=>(rewrite m pre arg x).value) := by
  induction os with
  | nil=>rfl
  | cons o os ih=>simp [rewriteOuts,ih]

theorem rewriteOuts_cost (m pre:U) (arg:List U) (os:List U) (B:Nat)
    (h:∀ x∈os,(rewrite m pre arg x).ticks≤B) :
    (rewriteOuts m pre arg os).ticks≤os.length*(B+1)+1 := by
  induction os with
  | nil=>simp [rewriteOuts]
  | cons o os ih=>
    have h1:=h o (by simp)
    have h2:=ih (fun x hx=>h x (by simp [hx]))
    simp only [rewriteOuts,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem emitted_outs {n m k l p:Nat} (arg:Fin m→Output n k) (out:Fin p→Output m l) :
    (rewriteOuts (u m) (u (n+k)) (argTokens arg) (argTokens out)).outs =
      argTokens (fun i=>crossOutput arg (out i)) := by
  rw [rewriteOuts_exact]
  unfold argTokens
  rw [List.map_ofFn]
  congr
  funext i
  exact rewrite_output arg (out i)

theorem emitted_outs_cost {n m k l p:Nat} (arg:Fin m→Output n k) (out:Fin p→Output m l) :
    (rewriteOuts (u m) (u (n+k)) (argTokens arg) (argTokens out)).ticks ≤
      p*(addressBudget n m k (m+l)+1)+1 := by
  have h:=rewriteOuts_cost (u m) (u (n+k)) (argTokens arg) (argTokens out)
    (addressBudget n m k (m+l)) (by
      intro o ho
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ho
      have h1:=rewrite_cost arg (outputCode (out i))
      have h2:=outputCode_bound (out i)
      unfold addressBudget
      omega)
  simpa [argTokens] using h

structure RawFamily where
  count : U
  rows : List UGate
  outs : List U

def rawFamily {n m:Nat} (F:Family n m):RawFamily :=
  ⟨u F.gates,gateRows F.G,argTokens F.out⟩

def gateCells : UGate→Nat
  | .zero | .one=>1
  | .copy a | .neg a=>a.length+2
  | .xor a b | .and a b=>a.length+b.length+3

def rowsCells : List UGate→Nat
  | []=>1
  | g::gs=>gateCells g+rowsCells gs

theorem gateCells_bound {n i:Nat} (g:Op (Fin n⊕Fin i)) :
    gateCells (tokenGate g)≤2*(n+i)+3 := by
  have h (a:Fin n⊕Fin i): operandCode a<n+i:=operandCode_bound a
  cases g with
  | zero=>simp [tokenGate,mapOp,gateCells]
  | one=>simp [tokenGate,mapOp,gateCells]
  | copy a=>have ha:=h a; simp [tokenGate,mapOp,gateCells,u]; omega
  | neg a=>have ha:=h a; simp [tokenGate,mapOp,gateCells,u]; omega
  | xor a b=>have ha:=h a; have hb:=h b; simp [tokenGate,mapOp,gateCells,u]; omega
  | and a b=>have ha:=h a; have hb:=h b; simp [tokenGate,mapOp,gateCells,u]; omega

theorem rowsCells_bound (rows:List UGate) (B:Nat) (h:∀ g∈rows,gateCells g≤B) :
    rowsCells rows≤rows.length*B+1 := by
  induction rows with
  | nil=>simp [rowsCells]
  | cons g gs ih=>
    have h1:=h g (by simp)
    have h2:=ih (fun x hx=>h x (by simp [hx]))
    simp only [rowsCells,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem gateRows_cells {n k:Nat} (G:Program n k) :
    rowsCells (gateRows G)≤k*(2*(n+k)+3)+1 := by
  have h:=rowsCells_bound (gateRows G) (2*(n+k)+3) (by
    intro g hg
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hg
    have h1:=gateCells_bound (G i)
    omega)
  simpa [gateRows] using h

structure FamilyRun where
  result : RawFamily
  ticks : Nat

/-- Actual one-block transition in unary token representation.
    The old gate block remains unchanged and the newly rewired block
    appends to it. Charge copying the entire old block as a safe bound. -/
def composeRaw (n m:U) (A B:RawFamily):FamilyRun :=
  let pre:=n++A.count
  let g:=rewriteBlock m pre A.outs B.rows
  let o:=rewriteOuts m pre A.outs B.outs
  ⟨⟨A.count++B.count,A.rows++g.rows,o.outs⟩,
    g.ticks+o.ticks+rowsCells A.rows+2*n.length+2*A.count.length+B.count.length+4⟩

theorem composeRaw_exact {n m p:Nat} (A:Family n m) (B:Family m p) :
    (composeRaw (u n) (u m) (rawFamily A) (rawFamily B)).result=rawFamily (compose A B) := by
  have hu (a b:Nat):u a++u b=u (a+b):=by simp only [u,←List.replicate_add]
  simp only [composeRaw,rawFamily,hu,compose]
  rw [←old_new_rows,emitted_outs]

theorem composeRaw_cost {n m p:Nat} (A:Family n m) (B:Family m p) :
    (composeRaw (u n) (u m) (rawFamily A) (rawFamily B)).ticks≤
      B.gates*(2*addressBudget n m A.gates (m+B.gates)+1)+1+
      p*(addressBudget n m A.gates (m+B.gates)+1)+1+
      A.gates*(2*(n+A.gates)+3)+1+2*n+2*A.gates+B.gates+4 := by
  have hu (a b:Nat):u a++u b=u (a+b):=by simp only [u,←List.replicate_add]
  have hg:=emitted_block_cost B.G A.out
  have ho:=emitted_outs_cost A.out B.out
  have hc:=gateRows_cells A.G
  simp only [composeRaw,rawFamily,hu]
  simp only [show ∀ a : Nat, (u a).length=a from fun a=>by simp [u]]
  omega

end ATG.PaperIVCompiler1090
