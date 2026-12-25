import PaperIVCompilerTotal1091

/-! Direct circuit-to-CNF generation on unary tokens from actual raw
circuit rows. No typed gate parsing or random access is required here.
All clause patterns and polarity checks are finite truth-table operations. -/
namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080 ATG.PaperIVBalanced1087
open ATG.PaperIVBalanced1078 ATG.PaperIVCounting1088

def tokenWire {n k:Nat} (w:Wire n k):U:=u (codeWire w)
def rawEquation {n k:Nat} (e:GateEquation (Wire n k)):GateEquation U:=
  mapEquation tokenWire e

def rawGateEquation (z:U) (g:UGate):GateEquation U :=
  g.compile [] z (fun a=>()::a)

theorem token_operand {n k:Nat} (i:Fin k) (a:Fin n⊕Fin i.val):
    tokenWire (operand i a)=()::u (operandCode a) := by
  cases a with
  | inl j=>rfl
  | inr j=>
    change u (n+1+j.val)=()::u (n+j.val)
    rw [show n+1+j.val=n+j.val+1 from by omega]
    rfl

theorem rawGateEquation_exact {n k:Nat} (G:Program n k) (i:Fin k) :
    rawGateEquation (u (n+1+i.val)) (tokenGate (G i))=
      rawEquation ((G i).compile chart (wire i) (operand i)) := by
  cases h:G i <;> simp only [rawGateEquation,tokenGate,mapOp,h,Op.compile,rawEquation,mapEquation,
    token_operand]
  all_goals rfl

/-- Actual forward streaming row addresses, one increment per gate. -/
def rawGateEquations (z:U):List UGate→List (GateEquation U)
  | []=>[]
  | g::gs=>rawGateEquation z g::rawGateEquations (()::z) gs

theorem rawGateEquations_ofFn {k:Nat} (z:Nat) (gs:Fin k→UGate) :
    rawGateEquations (u z) (List.ofFn gs)=
      List.ofFn (fun i:Fin k=>rawGateEquation (u (z+i.val)) (gs i)) := by
  induction k generalizing z with
  | zero=>rfl
  | succ k ih=>
    simp only [List.ofFn_succ,rawGateEquations]
    change rawGateEquation (u z) (gs 0)::rawGateEquations (u (z+1)) (List.ofFn (gs∘Fin.succ))=_
    rw [ih]
    congr 1
    congr 1
    funext i
    simp [Function.comp_def,Fin.val_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

def rawGuards (n:U):List (GateEquation U) :=
  (enumerate n (u 1)).map (fun a=>.inputGuard a [])

theorem rawGuards_exact (n k:Nat):
    rawGuards (u n)=(guards n k).map rawEquation := by
  rw [rawGuards,enumerate_exact]
  simp [guards,List.map_ofFn,List.finRange,Function.comp_def,rawEquation,mapEquation,tokenWire,codeWire,chart,input]
  congr 1
  funext i
  congr 2
  omega

theorem rawGateRows_exact {n k:Nat} (G:Program n k):
    rawGateEquations (u (n+1)) (gateRows G)=
      (ATG.PaperIVBalanced1079.gateRows G).map rawEquation := by
  rw [gateRows,rawGateEquations_ofFn]
  simp only [ATG.PaperIVBalanced1079.gateRows,List.finRange,List.map_ofFn,Function.comp_def]
  congr 1
  funext i
  exact rawGateEquation_exact G i

def rawSourceEquations (n:U) (gs:List UGate):List (GateEquation U):=
  rawGuards n++rawGateEquations (()::n) gs

theorem rawSourceEquations_exact {n k:Nat} (G:Program n k) :
    rawSourceEquations (u n) (gateRows G)=(sourceRows G).map rawEquation := by
  change rawGuards (u n)++rawGateEquations (u (n+1)) (gateRows G)=_
  rw [rawGuards_exact n k,rawGateRows_exact,sourceRows,List.map_append]

/-- Raw clauses retain triples of actual unary variable addresses and bits. -/
abbrev UClause := Clause U

def mapRawClause {n k:Nat} (c:Clause (Wire n k)):UClause:=
  fun j=>(tokenWire (c j).1,(c j).2)

theorem gateClause_map {n k:Nat} (r:GateEquation (Wire n k)) (i:Fin 8) :
    gateClause (rawEquation r) i=mapRawClause (gateClause r i) := by
  funext j
  cases r <;> fin_cases i <;> fin_cases j <;> rfl

def rawClauses (rs:List (GateEquation U)):List UClause :=
  rs.flatMap (fun r=>List.ofFn (gateClause r))

def rawCNFClauses (n:U) (C:RawSingle):List UClause :=
  pin [] true::pin (()::C.out) true::rawClauses (rawSourceEquations n C.rows)

theorem mapClause_raw {n k:Nat} (c:Clause (Wire n k)) :
    (fun j=>(u ((mapClause c j).1.val),(mapClause c j).2))=mapRawClause c:=rfl

theorem rawCNFClauses_exact {n:Nat} (C:Compiled n):
    rawCNFClauses (u n) (rawSingle C)=
      List.ofFn (fun j=>fun i=>(u ((circuitCNF C.G (outputWire C.out) j i).1.val),(circuitCNF C.G (outputWire C.out) j i).2)) := by
  rw [List.ofFn_add]
  have he : (List.ofFn (fun j:Fin 2=>fun i=>(u ((circuitCNF C.G (outputWire C.out)
    (Fin.castAdd ((n+C.gates)*8) j) i).1.val),(circuitCNF C.G (outputWire C.out)
    (Fin.castAdd ((n+C.gates)*8) j) i).2))) =
    [pin ([]:U) true,pin (()::u (outputCode C.out)) true] := by
    simp only [List.ofFn_succ,List.ofFn_zero]
    have hp:=circuitCNF_pin C.G (outputWire C.out)
    change (fun i=>(u ((circuitCNF C.G (outputWire C.out) (Fin.castAdd ((n+C.gates)*8) (0:Fin 2)) i).1.val),_))::_=_
    -- Reduce both pins directly by their finite definitions.
    simp only [circuitCNF,Fin.addCases_left]
    congr 1
    · funext i
      fin_cases i <;> rfl
    · congr 1
      funext i
      have h:=outputVar_token C.out
      fin_cases i <;> simp [mapClause,pin,triple,h,u,List.replicate_succ]
  have hg : (List.ofFn (fun j:Fin ((n+C.gates)*8)=>fun i=>
    (u ((circuitCNF C.G (outputWire C.out) (Fin.natAdd 2 j) i).1.val),
      (circuitCNF C.G (outputWire C.out) (Fin.natAdd 2 j) i).2))) =
    rawClauses (rawSourceEquations (u n) (gateRows C.G)) := by
    rw [List.ofFn_mul,rawSourceEquations_exact]
    simp only [rawClauses,List.flatMap_def,List.map_map]
    congr 1
    apply List.ext_getElem
    · simp [sourceRows_length]
    · intro i hi hi'
      simp only [List.getElem_map,List.getElem_ofFn]
      congr 1
      funext j
      rw [gateClause_map]
      have hi0:i<n+C.gates:=by simpa [sourceRows_length] using hi'
      have hc:=circuitCNF_gate C.G (outputWire C.out) ⟨i,hi0⟩ j
      have hh : (⟨8*i+j.val,by omega⟩:Fin ((n+C.gates)*8))=
          ⟨i*8+j.val,by omega⟩ := Fin.ext (by change 8*i+j.val=i*8+j.val; omega)
      rw [hh] at hc
      rw [hc]
      rfl
  change rawCNFClauses (u n) (rawSingle C)= (List.ofFn (fun j:Fin 2=>fun i=>(u ((circuitCNF C.G (outputWire C.out) (Fin.castAdd ((n+C.gates)*8) j) i).1.val),(circuitCNF C.G (outputWire C.out) (Fin.castAdd ((n+C.gates)*8) j) i).2))) ++ _
  rw [he,hg]
  rfl

end ATG.PaperIVCompiler1090
