import PaperIVCompilerStep1091
import PaperIVCountingSource1088
import Mathlib.Data.List.OfFn

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080 ATG.PaperIVBalanced1087
open ATG.PaperIVVerifier1088 ATG.PaperIVCounting1088 ATG.PaperIVSeries1082.Word ATG.PaperIVCoordinate1087
open PNP.TM PNP.Strings

theorem gateField_chunks {n k:Nat} (G:Program n k) :
    gateFields G = (List.ofFn (fun i:Fin k=>List.ofFn (fun j:Fin 3=>
      codeField (encodeGate (G i)) j))).flatten := by
  unfold gateFields
  rw [List.ofFn_mul]
  congr 1
  congr 1
  funext i
  congr 1
  funext j
  have he:=gateField_read G i j
  have hi : 3*i.val+j.val < (gateFields G).length := by rw [gateFields_length]; omega
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi] at he
  simp only [Option.getD_some,gateFields,List.getElem_ofFn] at he
  convert he using 1 <;> simp [Nat.mul_comm]

theorem allGateTokens_exact {n k:Nat} (G:Program n k) :
    allGateTokens (gateRows G)=(gateFields G).map u := by
  rw [gateField_chunks]
  simp only [allGateTokens,gateRows,List.flatMap_def,List.map_ofFn,Function.comp_def,
    gateTokens_exact,List.map_flatten]

theorem outputVar_token {n k:Nat} (o:Output n k) :
    (toVar (outputWire o)).val=outputCode o+1 := by
  cases o <;> simp [outputWire,toVar,codeWire,outputCode,input,wire] <;> omega

def unaryToken (x:U):List Bool := x.map (fun _=>true)++[false]

theorem unaryToken_exact (x:Nat):unaryToken (u x)=unary x := by
  simp [unaryToken,u,unary]

def serializeSingle (n:U) (C:RawSingle):PackRun :=
  let width:=n++C.count++u 6
  let tokens:=(()::C.out)::allGateTokens C.rows
  let r:=packFields width tokens
  ⟨unaryToken n++unaryToken C.count++r.bits,
    r.ticks+2*n.length+2*C.count.length+6⟩

theorem serializeSingle_exact {n:Nat} (C:Compiled n) :
    (serializeSingle (u n) (rawSingle C)).bits=circuitInput C.G (outputWire C.out) := by
  simp only [serializeSingle,rawSingle,u_append,allGateTokens_exact,unaryToken_exact]
  have hx : ∀ x∈((toVar (outputWire C.out)).val::gateFields C.G),x<2^(circuitWidth n C.gates) := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · have h:outputCode C.out<n+C.gates:=outputCode_bound C.out
      rw [outputVar_token]
      exact (show outputCode C.out+1<circuitWidth n C.gates by unfold circuitWidth; omega).trans Nat.lt_two_pow_self
    · exact gateFields_bit_bound C.G x hx
  have hp:=packFields_exact (circuitWidth n C.gates) ((toVar (outputWire C.out)).val::gateFields C.G) hx
  simp only [List.map_cons,List.flatMap_cons,outputVar_token,circuitWidth] at hp
  change unary n++unary C.gates++(packFields (u (n+C.gates+6))
    (u (outputCode C.out+1)::List.map u (gateFields C.G))).bits=_
  rw [hp]
  simp [circuitInput,circuitWidth,outputVar_token,List.append_assoc]

theorem serializeSingle_cost {n:Nat} (C:Compiled n) :
    (serializeSingle (u n) (rawSingle C)).ticks≤
      1+(3*C.gates+1)*((n+C.gates+6)+2+(n+C.gates+6)*((n+C.gates+6)+2))+
      2*n+2*C.gates+6 := by
  let W:=n+C.gates+6
  have hx : ∀ x∈((toVar (outputWire C.out)).val::gateFields C.G),x≤W := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · have h:=outputCode_bound C.out
      rw [outputVar_token]
      dsimp [W]; omega
    · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx
      have h:=gateFields_bound (C.G ⟨i.val/3,by omega⟩) ⟨i.val%3,by omega⟩
      dsimp [gateFieldAt,W]
      omega
  have hp:=packFields_cost W W ((toVar (outputWire C.out)).val::gateFields C.G) hx (Nat.lt_two_pow_self)
  simp only [serializeSingle,rawSingle,u_append,allGateTokens_exact,show ∀ x:Nat,(u x).length=x from fun x=>by simp [u]]
  simp only [List.map_cons,outputVar_token,List.length_cons,gateFields_length] at hp
  change (packFields (u W) (u (outputCode C.out+1)::List.map u (gateFields C.G))).ticks+2*n+2*C.gates+6≤_
  dsimp [W] at hp
  have hm : C.gates*3+1=3*C.gates+1:=by omega
  rw [hm] at hp
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right hp _) _) _

/-- Run the actual raw initialization, transition template construction,
    T repeated layer composition and final accept-wire selection. -/
def fullRaw {n:Nat} (tm:TM n) (x:BitString) (d T:Nat):SingleRun :=
  let A:=initTemplate tm x d T
  let B:=stepTemplate (B:=verifierB x d T) tm
  let F:=fields n (verifierB x d T)
  let C:=repeatRaw (u d) (u F.length) A.result B.result (u T)
  let s:=fieldScan (.state ⟨n,by omega⟩) (u (n+verifierB x d T+5)) F
  let o:=lookup s.value C.result.outs
  ⟨⟨C.result.count,C.result.rows,o.value⟩,A.ticks+B.ticks+C.ticks+s.ticks+o.ticks⟩

theorem fullRaw_exact {n:Nat} (tm:TM n) (x:BitString) (d T:Nat) :
    (fullRaw tm x d T).result=rawSingle (verifierCompiled tm x d T) := by
  simp only [fullRaw,initTemplate_exact,stepTemplate_exact]
  rw [repeatRaw_exact,repeat_verifier_family]
  simp only [fieldScan_exact]
  simp only [rawFamily,rawSingle,verifierCompiled]
  congr 1
  rw [lookup_exact _ _ (by simp [argTokens]; exact (fieldIndex (.state ⟨n,by omega⟩)).isLt)]
  simp [argTokens,fieldIndex]

def emitVerifierInput {n:Nat} (tm:TM n) (x:BitString) (d T:Nat):PackRun :=
  let C:=fullRaw tm x d T
  let r:=serializeSingle (u d) C.result
  ⟨r.bits,C.ticks+r.ticks⟩

theorem emitVerifierInput_exact {n:Nat} (tm:TM n) (x:BitString) (d T:Nat) :
    (emitVerifierInput tm x d T).bits=
      circuitInput (verifierCompiled tm x d T).G (outputWire (verifierCompiled tm x d T).out) := by
  simp only [emitVerifierInput,fullRaw_exact,serializeSingle_exact]

theorem emitted_native_query (V:ATG.PaperIVNativeCounting1088.ClockVerifier) (x:BitString) :
    rawCircuitReduction (emitVerifierInput V.tm x (ATG.PaperIVNativeTableauCount1088.width V x)
      (ATG.PaperIVNativeCounting1088.clockBudget V x)).bits =
      ATG.PaperIVNativeCoordinate1089.nativeQuery V x := by
  rw [emitVerifierInput_exact,rawCircuitReduction_roundtrip]
  rfl

end ATG.PaperIVCompiler1090
