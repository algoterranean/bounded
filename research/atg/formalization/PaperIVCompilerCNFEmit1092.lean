import PaperIVCompilerCNFRows1092

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080 ATG.PaperIVBalanced1087
open ATG.PaperIVBalanced1078 ATG.PaperIVCounting1088 ATG.PaperIVCoordinate1087 ATG.PaperIVSeries1082.Word

def literalToken (l:U×Bool):U := l.1++l.1++(if l.2 then [()] else [])

theorem literalToken_exact {n:Nat} (l:Fin n×Bool):
    literalToken (u l.1.val,l.2)=u (literalCode l) := by
  rcases l with ⟨v,b⟩
  cases b
  · change u v.val++u v.val++u 0=u (2*v.val+0)
    rw [u_append,u_append,Nat.two_mul]
  · change u v.val++u v.val++u 1=u (2*v.val+1)
    rw [u_append,u_append,Nat.two_mul]

structure TokenRun where
  tokens:List U
  ticks:Nat

/-- Three literal tokens, supplied by finite clause-pattern dispatch,
    and a forward traversal of each unary address twice. -/
def emitClause (c:UClause):TokenRun :=
  let l:=List.ofFn (fun i:Fin 3=>literalToken (c i))
  ⟨l, (List.ofFn (fun i:Fin 3=>2*(c i).1.length+4)).sum+1⟩

def emitTokens : List UClause→TokenRun
  | []=>⟨[],1⟩
  | c::cs=>let a:=emitClause c;let b:=emitTokens cs
           ⟨a.tokens++b.tokens,a.ticks+b.ticks+1⟩

theorem emitTokens_exact (cs:List UClause) :
    (emitTokens cs).tokens=cs.flatMap (fun c=>List.ofFn (fun i:Fin 3=>literalToken (c i))) := by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>simp [emitTokens,emitClause,ih]

theorem emitClause_cost (c:UClause) (N:Nat) (h:∀ i,(c i).1.length≤N):
    (emitClause c).ticks≤6*N+13 := by
  simp only [emitClause,List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil]
  have h0:=h 0
  have h1:=h 1
  have h2:=h 2
  change 2*(c 0).1.length+4+(2*(c 1).1.length+4+(2*(c 2).1.length+4+0))+1≤_
  omega

theorem emitTokens_cost (cs:List UClause) (N:Nat) (h:∀ c∈cs,∀ i,(c i).1.length≤N) :
    (emitTokens cs).ticks≤1+cs.length*(6*N+14) := by
  induction cs with
  | nil=>simp [emitTokens]
  | cons c cs ih=>
    have ha:=emitClause_cost c N (h c (by simp))
    have hb:=ih (fun d hd=>h d (by simp [hd]))
    simp only [emitTokens,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem rawCNF_chunks {n m:Nat} (F:ATG.PaperIVCoordinate1077.CNF3 n m):
    rawCNF F=(List.ofFn (fun j:Fin m=>List.ofFn (fun i:Fin 3=>literalCode (F j i)))).flatten := by
  unfold rawCNF
  rw [List.ofFn_mul]
  congr 1
  congr 1
  funext j
  congr 1
  funext i
  have hd : (j.val*3+i.val)/3=j.val:=by omega
  have hm : (j.val*3+i.val)%3=i.val:=by omega
  simp [codeAt,hd,hm]

theorem emitted_tokens_exact {n:Nat} (C:Compiled n):
    (emitTokens (rawCNFClauses (u n) (rawSingle C))).tokens=
      (rawCNF (circuitCNF C.G (outputWire C.out))).map u := by
  rw [emitTokens_exact,rawCNFClauses_exact,rawCNF_chunks]
  simp only [List.flatMap_def,List.map_ofFn,List.map_flatten,Function.comp_def,literalToken_exact]

theorem emitted_tokens_cost {n:Nat} (C:Compiled n):
    (emitTokens (rawCNFClauses (u n) (rawSingle C))).ticks≤
      1+(2+(n+C.gates)*8)*(6*(n+C.gates+1)+14) := by
  have h:=emitTokens_cost (rawCNFClauses (u n) (rawSingle C)) (n+C.gates+1) (by
    intro c hc i
    rw [rawCNFClauses_exact] at hc
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hc
    have hi:((circuitCNF C.G (outputWire C.out) j i).1).val<n+C.gates+1:=
      (circuitCNF C.G (outputWire C.out) j i).1.isLt
    simp [u])
  simpa only [rawCNFClauses_exact,List.length_ofFn] using h

/-- Literal clause generation cost: actual guard and gate scans plus
    finite per-row 8-pattern clause production; charge each stored
    address copy at unary width. Computed by recursing over real rows. -/
def eqCells : GateEquation U→Nat
  | .inputGuard a t=>a.length+t.length+3
  | .zero z=>z.length+2
  | .one z t | .copy z t | .fixed z t=>z.length+t.length+3
  | .neg z a t | .xor z a t | .and z a t=>z.length+a.length+t.length+4

def equationScanCost : List (GateEquation U)→Nat
  | []=>1
  | r::rs=>32*(eqCells r+1)+equationScanCost rs

theorem eqCells_bound {n k:Nat} (r:GateEquation (Wire n k)):
    eqCells (rawEquation r)≤3*(n+k+1)+4 := by
  have h (w:Wire n k):(tokenWire w).length≤n+k+1:=by
    simp [tokenWire,u]; exact Nat.le_of_lt (codeWire_bound w)
  cases r with
  | inputGuard a t=>have ha:=h a;have ht:=h t;simp only [eqCells,rawEquation,mapEquation];omega
  | zero z=>have hz:=h z;simp only [eqCells,rawEquation,mapEquation];omega
  | one z t=>have hz:=h z;have ht:=h t;simp only [eqCells,rawEquation,mapEquation];omega
  | copy z t=>have hz:=h z;have ht:=h t;simp only [eqCells,rawEquation,mapEquation];omega
  | fixed z t=>have hz:=h z;have ht:=h t;simp only [eqCells,rawEquation,mapEquation];omega
  | neg z a t=>have hz:=h z;have ha:=h a;have ht:=h t;simp only [eqCells,rawEquation,mapEquation];omega
  | xor z a t=>have hz:=h z;have ha:=h a;have ht:=h t;simp only [eqCells,rawEquation,mapEquation];omega
  | and z a t=>have hz:=h z;have ha:=h a;have ht:=h t;simp only [eqCells,rawEquation,mapEquation];omega

theorem equationScanCost_bound (rs:List (GateEquation U)) (N:Nat) (h:∀ r∈rs,eqCells r≤N):
    equationScanCost rs≤1+rs.length*(32*(N+1)) := by
  induction rs with
  | nil=>simp [equationScanCost]
  | cons r rs ih=>
    have h1:=h r (by simp)
    have h2:=ih (fun a ha=>h a (by simp [ha]))
    simp only [equationScanCost,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem rawSourceScan_cost {n k:Nat} (G:Program n k):
    equationScanCost (rawSourceEquations (u n) (gateRows G))≤
      1+(n+k)*32*(3*(n+k+1)+5) := by
  rw [rawSourceEquations_exact]
  have h:=equationScanCost_bound ((sourceRows G).map rawEquation) (3*(n+k+1)+4) (by
    intro r hr
    obtain ⟨g,_,rfl⟩:=List.mem_map.mp hr
    exact eqCells_bound g)
  simp only [List.length_map,sourceRows_length] at h
  simpa [Nat.mul_assoc] using h

def emitSource (n:U) (C:RawSingle):PackRun :=
  let v:=()::(n++C.count)
  let cs:=rawCNFClauses n C
  let m:=cs.map (fun _=>())
  let ts:=emitTokens cs
  let w:=()::(v++v)
  let p:=packFields w ts.tokens
  ⟨unaryToken v++unaryToken m++p.bits,
    equationScanCost (rawSourceEquations n C.rows)+ts.ticks+p.ticks+v.length+m.length+10⟩

theorem emitSource_exact {n:Nat} (C:Compiled n):
    (emitSource (u n) (rawSingle C)).bits=circuitSourceBits C.G (outputWire C.out) := by
  let F:=circuitCNF C.G (outputWire C.out)
  let v:=n+C.gates+1
  let m:=2+(n+C.gates)*8
  have hv : ()::(u n++u C.gates)=u v:=by rw [u_append];rfl
  have hm : (rawCNFClauses (u n) (rawSingle C)).map (fun _=>())=u m:=by
    rw [rawCNFClauses_exact,List.map_ofFn]
    change List.ofFn (fun _ : Fin m=>())=u m
    simp [u,List.ofFn_const]
  have hw : ()::(u v++u v)=u (2*v+1):=by rw [u_append,Nat.two_mul];rfl
  have hp:=packFields_exact (2*v+1) (rawCNF F) (fun a ha=>
    (rawCNF_bound F a ha).trans (by
      have h:2*v+1<2^(2*v+1):=Nat.lt_two_pow_self
      change 2*v<2^(2*v+1)
      omega))
  simp only [emitSource]
  change unaryToken (()::(u n++u C.gates))++unaryToken ((rawCNFClauses (u n) (rawSingle C)).map (fun _=>()))++
    (packFields (()::((()::(u n++u C.gates))++(()::(u n++u C.gates)))) (emitTokens (rawCNFClauses (u n) (rawSingle C))).tokens).bits=_
  rw [hv,hm,hw,emitted_tokens_exact,unaryToken_exact,unaryToken_exact]
  change unary v++unary m++(packFields (u (2*v+1)) ((rawCNF F).map u)).bits=_
  rw [hp]
  rfl

theorem emitSource_cost {n:Nat} (C:Compiled n):
    let V:=n+C.gates+1
    let M:=2+(n+C.gates)*8
    let W:=2*V+1
    (emitSource (u n) (rawSingle C)).ticks≤
      (1+(n+C.gates)*32*(3*V+5))+(1+M*(6*V+14))+
      (1+(M*3)*(W+2+(2*V)*(W+2)))+V+M+10 := by
  dsimp
  let V:=n+C.gates+1
  let M:=2+(n+C.gates)*8
  let W:=2*V+1
  let F:=circuitCNF C.G (outputWire C.out)
  have hv : ()::(u n++u C.gates)=u V:=by rw [u_append];rfl
  have hm : (rawCNFClauses (u n) (rawSingle C)).map (fun _=>())=u M:=by
    rw [rawCNFClauses_exact,List.map_ofFn]
    change List.ofFn (fun _ : Fin M=>())=u M
    simp [u,List.ofFn_const]
  have hw : ()::(u V++u V)=u W:=by rw [u_append];change _=u (2*V+1);rw [Nat.two_mul];rfl
  have hb:2*V<2^W:=by
    have h:W<2^W:=Nat.lt_two_pow_self
    dsimp [W] at h ⊢; omega
  have hp:=packFields_cost W (2*V) (rawCNF F) (fun a ha=>(rawCNF_bound F a ha).le) hb
  rw [rawCNF_length] at hp
  have hr:=rawSourceScan_cost C.G
  have ht:=emitted_tokens_cost C
  simp only [emitSource]
  change equationScanCost (rawSourceEquations (u n) (gateRows C.G))+
    (emitTokens (rawCNFClauses (u n) (rawSingle C))).ticks+
    (packFields (()::((()::(u n++u C.gates))++(()::(u n++u C.gates)))) (emitTokens (rawCNFClauses (u n) (rawSingle C))).tokens).ticks+
    (()::(u n++u C.gates)).length+((rawCNFClauses (u n) (rawSingle C)).map (fun _=>())).length+10≤_
  rw [hv,hm,hw,emitted_tokens_exact]
  simp only [show ∀ a:Nat,(u a).length=a from fun a=>by simp [u]]
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add hr ht) hp) _) _) _

end ATG.PaperIVCompiler1090
