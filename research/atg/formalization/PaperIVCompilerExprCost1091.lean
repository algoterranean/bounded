import PaperIVCompilerExpr1091

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080
open ATG.PaperIVVerifier1088 ATG.PaperIVCounting1088

theorem snocRaw_dom {n:Nat} (A:Compiled n) (g:Op (Output n A.gates)) (N:Nat)
    (hn:n≤N) (ha:A.gates≤N) :
    (snocRaw (u n) (rawSingle A) (tokenGate g)).ticks≤20*(N+1)^2 := by
  have hr:=gateRows_cells A.G
  have hg:=gateCells_bound g
  simp only [snocRaw,rawSingle,u,List.length_replicate]
  calc
    _ ≤ A.gates*(2*(n+A.gates)+3)+1+(2*(n+A.gates)+3)+n+2*A.gates+3 := by omega
    _ ≤ N*(2*(N+N)+3)+1+(2*(N+N)+3)+N+2*N+3 := by gcongr
    _ ≤ _ := by nlinarith

theorem joinRaw_dom {n:Nat} (A B:Compiled n) (N:Nat)
    (hn:n≤N) (ha:A.gates≤N) (hb:B.gates≤N) :
    (joinRaw (u n) (rawSingle A) (rawSingle B)).2.2≤60*(N+1)^3 := by
  let arg:Fin n→Output n A.gates := Sum.inl
  have hg:=emitted_block_cost B.G arg
  have hB:=addressBudget_dom n n A.gates (n+B.gates) N hn hn ha (by omega)
  have ho:=rewrite_cost arg (outputCode B.out)
  have hb' := outputCode_bound B.out
  have hB' : (rewrite (u n) (u (n+A.gates)) (argTokens arg) (u (outputCode B.out))).ticks≤10*(N+1)^2 := by
    have hh:=addressBudget_dom n n A.gates (outputCode B.out) N hn hn ha (by omega)
    exact ho.trans hh
  have hr:=gateRows_cells A.G
  simp only [joinRaw,rawSingle,u_append,idTokens_exact n A.gates,
    show ∀ x:Nat,(u x).length=x from fun x=>by simp [u]]
  change (rewriteBlock (u n) (u (n+A.gates)) (argTokens arg) (gateRows B.G)).ticks+
    (rewrite (u n) (u (n+A.gates)) (argTokens arg) (u (outputCode B.out))).ticks+
    rowsCells (gateRows A.G)+n*(n+2)+1+2*n+2*A.gates+B.gates+4≤_
  calc
    _ ≤ B.gates*(2*(10*(N+1)^2)+1)+1+10*(N+1)^2+
      A.gates*(2*(n+A.gates)+3)+1+n*(n+2)+1+2*n+2*A.gates+B.gates+4 := by
      have hp : B.gates*(2*addressBudget n n A.gates (n+B.gates)+1)≤
          B.gates*(2*(10*(N+1)^2)+1) := by gcongr
      omega
    _ ≤ N*(2*(10*(N+1)^2)+1)+1+10*(N+1)^2+
      N*(2*(N+N)+3)+1+N*(N+2)+1+2*N+2*N+N+4 := by gcongr
    _ ≤ _ := by nlinarith

theorem rawNeg_dom {n:Nat} (A:Compiled n) (r:SingleRun) (h:r.result=rawSingle A)
    (N:Nat) (hn:n≤N) (ha:A.gates≤N) :
    (rawNeg (u n) r).ticks≤r.ticks+20*(N+1)^2 := by
  simp only [rawNeg,h]
  exact Nat.add_le_add_left (snocRaw_dom A (.neg A.out) N hn ha) _

theorem rawAnd_dom {n:Nat} (A B:Compiled n) (r s:SingleRun)
    (hr:r.result=rawSingle A) (hs:s.result=rawSingle B)
    (N:Nat) (hn:n≤N) (hab:A.gates+B.gates≤N) :
    (rawAnd (u n) r s).ticks≤r.ticks+s.ticks+80*(N+1)^3 := by
  have hj:=joinRaw_dom A B N hn (by omega) (by omega)
  have hg:=snocRaw_dom (join A B) (.and (leftWire A B) (rightWire A B)) N hn
    (by simpa [join] using hab)
  simp only [rawAnd,hr,hs]
  have he : (snocRaw (u n) (joinRaw (u n) (rawSingle A) (rawSingle B)).1
      (.and (joinRaw (u n) (rawSingle A) (rawSingle B)).1.out
        (joinRaw (u n) (rawSingle A) (rawSingle B)).2.1)).ticks ≤20*(N+1)^2 := by
    rw [(joinRaw_exact A B).1,(joinRaw_exact A B).2]
    exact hg
  have hmul:20*(N+1)^2≤20*(N+1)^3:=by nlinarith
  omega

theorem compileRaw_cost {n:Nat} (e:Expr (Fin n)) (N:Nat) (hn:n≤N) (he:4*e.size≤N) :
    (compileRaw (u n) (renameExpr (fun i:Fin n=>u i.val) e)).ticks≤
      e.size*(200*(N+1)^3) := by
  let C:=200*(N+1)^3
  have hsq:20*(N+1)^2≤20*(N+1)^3:=by nlinarith
  have hnC:n+3≤C:=by dsimp [C]; nlinarith
  induction e with
  | constant b=>
    simp [compileRaw,renameExpr,rawConst,Expr.size,u]
    exact hnC
  | var i=>
    simp [compileRaw,renameExpr,rawVar,Expr.size,u]
    omega
  | neg e ih=>
    have he':4*e.size≤N:=by simp [Expr.size] at he; omega
    have h0:=ih he'
    have h1:=compile_size e
    have h2:=rawNeg_dom (compile e) _ (compileRaw_exact e) N hn (by omega)
    simp only [renameExpr,compileRaw,Expr.size,Nat.add_mul,Nat.one_mul]
    dsimp [C] at hnC
    omega
  | and a b ha hb=>
    have hs:4*a.size+4*b.size+4≤N:=by simp [Expr.size] at he; omega
    have ha':=ha (by omega)
    have hb':=hb (by omega)
    have h1:=compile_size a
    have h2:=compile_size b
    have h3:=rawAnd_dom (compile a) (compile b) _ _ (compileRaw_exact a) (compileRaw_exact b) N hn (by omega)
    simp only [renameExpr,compileRaw,Expr.size,Nat.add_mul,Nat.one_mul]
    omega
  | or a b ha hb=>
    have hs:4*a.size+4*b.size+4≤N:=by simp [Expr.size] at he; omega
    have ha':=ha (by omega)
    have hb':=hb (by omega)
    have h1:=compile_size a
    have h2:=compile_size b
    let ra:=compileRaw (u n) (renameExpr (fun i:Fin n=>u i.val) a)
    let rb:=compileRaw (u n) (renameExpr (fun i:Fin n=>u i.val) b)
    have hna:=rawNeg_dom (compile a) ra (compileRaw_exact a) N hn (by omega)
    have hnb:=rawNeg_dom (compile b) rb (compileRaw_exact b) N hn (by omega)
    have hjoin:(negCompiled (compile a)).gates+(negCompiled (compile b)).gates≤N:=by
      simp [negCompiled,appendGate]; omega
    have hand:=rawAnd_dom (negCompiled (compile a)) (negCompiled (compile b))
      (rawNeg (u n) ra) (rawNeg (u n) rb)
      (rawNeg_exact _ _ (compileRaw_exact a)) (rawNeg_exact _ _ (compileRaw_exact b)) N hn hjoin
    have hj2:(andCompiled (negCompiled (compile a)) (negCompiled (compile b))).gates≤N:=by
      simp [andCompiled,join,appendGate,negCompiled]; omega
    have hout:=rawNeg_dom (andCompiled (negCompiled (compile a)) (negCompiled (compile b)))
      (rawAnd (u n) (rawNeg (u n) ra) (rawNeg (u n) rb))
      (rawAnd_exact _ _ _ _ (rawNeg_exact _ _ (compileRaw_exact a)) (rawNeg_exact _ _ (compileRaw_exact b))) N hn hj2
    change (rawNeg (u n) (rawAnd (u n) (rawNeg (u n) ra) (rawNeg (u n) rb))).ticks≤_
    simp only [Expr.size,Nat.add_mul,Nat.one_mul]
    change ra.ticks≤a.size*(200*(N+1)^3) at ha'
    change rb.ticks≤b.size*(200*(N+1)^3) at hb'
    omega

end ATG.PaperIVCompiler1090
