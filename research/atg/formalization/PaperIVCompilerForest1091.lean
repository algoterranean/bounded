import PaperIVCompilerExprCost1091

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080
open ATG.PaperIVVerifier1088 ATG.PaperIVCounting1088

def rawForest {n:Nat} (F:Forest n):RawFamily :=
  ⟨u F.gates,gateRows F.G,F.outs.map (fun o=>u (outputCode o))⟩

def forestLink (n:U) (A:RawSingle) (B:RawFamily):FamilyRun :=
  let pre:=n++A.count
  let args:=idTokens n
  let g:=rewriteBlock n pre args B.rows
  let o:=rewriteOuts n pre args B.outs
  ⟨⟨A.count++B.count,A.rows++g.rows,A.out::o.outs⟩,
    g.ticks+o.ticks+rowsCells A.rows+n.length*(n.length+2)+1+
    2*n.length+2*A.count.length+B.count.length+4⟩

theorem forestLink_exact {n:Nat} (A:Compiled n) (B:Forest n) :
    (forestLink (u n) (rawSingle A) (rawForest B)).result=
    rawForest ⟨A.gates+B.gates,appendProgram A.G B.G Sum.inl,
      oldOutput B.gates A.out::B.outs.map (newOutput Sum.inl)⟩ := by
  simp only [forestLink,rawSingle,rawForest,u_append,idTokens_exact n A.gates,append_cross_eq,
    output_old_token,List.map_cons,List.map_map]
  rw [←old_new_rows,rewriteOuts_exact,List.map_map]
  congr 1
  congr 1
  congr 1
  funext o
  change (rewrite (u n) (u (n+A.gates)) (argTokens (fun i:Fin n=>(.inl i:Output n A.gates))) (u (outputCode o))).value=_
  rw [rewrite_output]
  cases o <;> rfl

def compileForestRaw (n:U):List (Expr U)→FamilyRun
  | []=>⟨⟨[],[],[]⟩,1⟩
  | f::fs=>let A:=compileRaw n f
           let B:=compileForestRaw n fs
           let C:=forestLink n A.result B.result
           ⟨C.result,A.ticks+B.ticks+C.ticks+1⟩

theorem compileForestRaw_exact {n:Nat} (fs:List (Expr (Fin n))) :
    (compileForestRaw (u n) (fs.map (renameExpr (fun i:Fin n=>u i.val)))).result=
      rawForest (forest fs) := by
  induction fs with
  | nil=>rfl
  | cons f fs ih=>
    simp only [List.map_cons,compileForestRaw,compileRaw_exact,ih,forest]
    exact forestLink_exact (compile f) (forest fs)

theorem rawForest_family {n m:Nat} (f:Fin m→Expr (Fin n)) :
    rawForest (forest (List.ofFn f))=rawFamily (compileFamily f) := by
  simp only [rawForest,rawFamily,compileFamily,argTokens]
  congr 1
  apply List.ext_getElem
  · simp [forest_length]
  · intro i hi hi'
    simp only [List.getElem_map,List.getElem_ofFn]

def compileFamilyRaw {n m:Nat} (f:Fin m→Expr (Fin n)):FamilyRun :=
  compileForestRaw (u n) ((List.ofFn f).map (renameExpr (fun j:Fin n=>u j.val)))

theorem compileFamilyRaw_exact {n m:Nat} (f:Fin m→Expr (Fin n)) :
    (compileFamilyRaw f).result=rawFamily (compileFamily f) := by
  rw [compileFamilyRaw,compileForestRaw_exact,rawForest_family]

theorem forestLink_dom {n:Nat} (A:Compiled n) (B:Forest n) (N:Nat)
    (hn:n≤N) (ha:A.gates≤N) (hb:B.gates≤N) (ho:B.outs.length≤N) :
    (forestLink (u n) (rawSingle A) (rawForest B)).ticks≤100*(N+1)^3 := by
  let arg:Fin n→Output n A.gates:=Sum.inl
  have hg:=emitted_block_cost B.G arg
  have hB:=addressBudget_dom n n A.gates (n+B.gates) N hn hn ha (by omega)
  have hh:=rewriteOuts_cost (u n) (u (n+A.gates)) (argTokens arg)
    (B.outs.map (fun o=>u (outputCode o))) (10*(N+1)^2) (by
      intro x hx
      obtain ⟨o,_,rfl⟩:=List.mem_map.mp hx
      have h1:=rewrite_cost arg (outputCode o)
      have h2:=outputCode_bound o
      exact h1.trans (addressBudget_dom n n A.gates (outputCode o) N hn hn ha (by omega)))
  simp only [List.length_map] at hh
  have hr:=gateRows_cells A.G
  simp only [forestLink,rawSingle,rawForest,u_append,idTokens_exact n A.gates,
    show ∀ x:Nat,(u x).length=x from fun x=>by simp [u]]
  change (rewriteBlock (u n) (u (n+A.gates)) (argTokens arg) (gateRows B.G)).ticks+
    (rewriteOuts (u n) (u (n+A.gates)) (argTokens arg) (B.outs.map (fun o=>u (outputCode o)))).ticks+
    rowsCells (gateRows A.G)+n*(n+2)+1+2*n+2*A.gates+B.gates+4≤_
  calc
    _ ≤ B.gates*(2*(10*(N+1)^2)+1)+1+B.outs.length*(10*(N+1)^2+1)+1+
      A.gates*(2*(n+A.gates)+3)+1+n*(n+2)+1+2*n+2*A.gates+B.gates+4 := by
      have ha' : B.gates*(2*addressBudget n n A.gates (n+B.gates)+1)≤
        B.gates*(2*(10*(N+1)^2)+1) := by gcongr
      omega
    _ ≤ N*(2*(10*(N+1)^2)+1)+1+N*(10*(N+1)^2+1)+1+
      N*(2*(N+N)+3)+1+N*(N+2)+1+2*N+2*N+N+4 := by gcongr
    _ ≤ _ := by nlinarith

theorem compileForestRaw_cost {n:Nat} (fs:List (Expr (Fin n))) (N:Nat)
    (hn:n≤N) (hs:4*(fs.map Expr.size).sum≤N) (hl:fs.length≤N) :
    (compileForestRaw (u n) (fs.map (renameExpr (fun i:Fin n=>u i.val)))).ticks≤
      1+(fs.map Expr.size).sum*(200*(N+1)^3)+fs.length*(100*(N+1)^3+1) := by
  induction fs with
  | nil=>simp [compileForestRaw]
  | cons f fs ih=>
    have hs':4*f.size+4*(fs.map Expr.size).sum≤N:=by simp at hs; omega
    have hf:=compileRaw_cost f N hn (by omega)
    have hrest:=ih (by omega) (by simp at hl; omega)
    have hg1:=compile_size f
    have hg2:=forest_size fs
    have hh:=forestLink_dom (compile f) (forest fs) N hn (by omega) (by omega)
      (by rw [forest_length]; simp at hl; omega)
    simp only [List.map_cons,compileForestRaw,compileRaw_exact,compileForestRaw_exact,
      List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem compileFamilyRaw_cost {n m:Nat} (f:Fin m→Expr (Fin n)) (N S:Nat)
    (hn:n≤N) (hm:m≤N) (hs:4*(m*S)≤N) (h:∀ i,(f i).size≤S) :
    (compileFamilyRaw f).ticks≤1+(m*S)*(200*(N+1)^3)+m*(100*(N+1)^3+1) := by
  have H (xs:List (Expr (Fin n))) (hx:∀ e∈xs,e.size≤S) :
      (xs.map Expr.size).sum≤xs.length*S := by
    induction xs with
    | nil=>simp
    | cons e es ih=>
      have h1:=hx e (by simp)
      have h2:=ih (fun a ha=>hx a (by simp [ha]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have hu:=H (List.ofFn f) (fun e he=>by obtain ⟨i,rfl⟩:=List.mem_ofFn.mp he;exact h i)
  simp only [List.length_ofFn] at hu
  rw [compileFamilyRaw]
  apply (compileForestRaw_cost (List.ofFn f) N hn (by omega) (by simpa)).trans
  rw [List.length_ofFn]
  gcongr

end ATG.PaperIVCompiler1090
