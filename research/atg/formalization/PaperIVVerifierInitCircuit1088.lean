import PaperIVVerifierLayerBound1088

/-! Actual initial-layer Boolean expressions in fixed-length witness
bits, with fixed input self-delimiting fixedPrefix. Initial tape cells are
not supplied by an oracle. Prefix markers and the empty certificate
case are accounted for. -/
namespace ATG.PaperIVVerifier1088
open PNP.TM PNP.TM.Tape PNP.Strings PNP.Complexity

def fixedPrefix (input:BitString):BitString := encodeSD input []
theorem prefix_length (input:BitString) : (fixedPrefix input).length=2*input.length+2 := by
  simp [fixedPrefix,encodeSD_length]

theorem input_prefix (input:BitString) (cert:BitString) :
    encodeSD input cert=fixedPrefix input++cert := by
  simp [fixedPrefix,encodeSD,List.append_assoc]

def cellExpr (prefixWord:BitString) (d j:Nat) (a:Option Symbol) : Expr (Fin d) :=
  if h:j<prefixWord.length then .constant (decide (a=some (bitToSymbol prefixWord[j])))
  else if h':j-prefixWord.length<d then
    match a with
    | some .zero=>.neg (.var ⟨j-prefixWord.length,h'⟩)
    | some .one=>.var ⟨j-prefixWord.length,h'⟩
    | _=>.constant false
  else .constant (decide (a=none))

theorem cell_expr_exact (prefixWord:BitString) {d:Nat} (x:Fin d→Bool) (j:Nat) (a:Option Symbol) :
    (cellExpr prefixWord d j a).eval x=
      decide (a=((prefixWord++certWord x).map bitToSymbol)[j]?) := by
  unfold cellExpr
  by_cases h:j<prefixWord.length
  · rw [dif_pos h,List.getElem?_map,List.getElem?_append_left h,List.getElem?_eq_getElem h]
    rfl
  · rw [dif_neg h,List.getElem?_map,List.getElem?_append_right (by omega)]
    by_cases h':j-prefixWord.length<d
    · rw [dif_pos h']
      unfold certWord
      rw [List.getElem?_ofFn,dif_pos h']
      cases a with
      | none=>rfl
      | some a=>cases a <;> cases hx:x ⟨j-prefixWord.length,h'⟩ <;> simp [Expr.eval,bitToSymbol,hx]
    · rw [dif_neg h',List.getElem?_eq_none (by simp [certWord];omega)]
      rfl

def initHead (input:BitString):Symbol := (initTape (fixedPrefix input)).head

theorem init_tape_fields (input cert:BitString) :
    (initTape (encodeSD input cert)).left=[] ∧
    (initTape (encodeSD input cert)).head=initHead input ∧
    (initTape (encodeSD input cert)).right=((fixedPrefix input++cert).map bitToSymbol).tail := by
  have h:=prefix_length input
  rw [input_prefix]
  unfold initHead
  cases hp:fixedPrefix input with
  | nil=>rw [hp] at h; simp at h
  | cons b bs=>simp [initTape,hp]

def initLayerExpr {n:Nat} (tm:TM n) (input:BitString) (d T:Nat) :
    Field n (2*input.length+2+d+T)→Expr (Fin d)
  | .state t=>.constant (decide (t.val=stateCode (.running tm.start)))
  | .head a=>.constant (decide (a=initHead input))
  | .left _ a=>.constant (decide (a=none))
  | .right i a=>cellExpr (fixedPrefix input) d (i.val+1) a

theorem init_layer_exact {n d:Nat} (tm:TM n) (input:BitString) (T:Nat) (x:Fin d→Bool)
    (f:Field n (2*input.length+2+d+T)) :
    (initLayerExpr tm input d T f).eval x =
      fieldBit (encode (pack (2*input.length+2+d+T) (initConfig tm (verifierInput input x)))) f := by
  obtain ⟨hL,hH,hR⟩:=init_tape_fields input (certWord x)
  cases f with
  | state t=>rfl
  | head a=>
    simp only [initLayerExpr,Expr.eval,fieldBit,encode,pack,initConfig,verifierInput]
    simp [hH,pack]
  | left i a=>
    simp [initLayerExpr,Expr.eval,fieldBit,encode,pack,initConfig,verifierInput,hL]
  | right i a=>
    simp only [initLayerExpr,fieldBit,encode,pack,initConfig,verifierInput]
    rw [cell_expr_exact]
    have htail : (((fixedPrefix input++certWord x).map bitToSymbol).tail)[i.val]? =
        ((fixedPrefix input++certWord x).map bitToSymbol)[i.val+1]? := by
      cases ((fixedPrefix input++certWord x).map bitToSymbol) <;> rfl
    simp [hR,htail]

theorem cell_expr_size (p:BitString) (d j:Nat) (a:Option Symbol) :
    (cellExpr p d j a).size≤2 := by
  unfold cellExpr
  split
  · simp [Expr.size]
  split
  · cases a with
    | none=>simp [Expr.size]
    | some a=>cases a <;> simp [Expr.size]
  · simp [Expr.size]

theorem init_layer_size {n:Nat} (tm:TM n) (input:BitString) (d T:Nat)
    (f:Field n (2*input.length+2+d+T)) : (initLayerExpr tm input d T f).size≤2 := by
  cases f <;> simp [initLayerExpr,Expr.size,cell_expr_size]

/-- Concrete layered circuit on d witness input bits; all layer
expressions are generated from the literal verifier transition table
and fixed fixedPrefix. Each field refers only to the previous layer. -/
def verifierCircuit {n d:Nat} (tm:TM n) (input:BitString) (T:Nat) (x:Fin d→Bool) : Bool :=
  exprRun tm (fun f=>(initLayerExpr tm input d T f).eval x) T (.state ⟨n,by omega⟩)

theorem verifier_circuit_exact {n d:Nat} (tm:TM n) (input:BitString) (T:Nat) (x:Fin d→Bool) :
    verifierCircuit tm input T x=true ↔ acceptsIn tm (encodeSD input (certWord x)) T := by
  unfold verifierCircuit
  have he:(fun f=>(initLayerExpr tm input d T f).eval x)=
      fieldBit (encode (pack (2*input.length+2+d+T) (initConfig tm (verifierInput input x)))) := by
    funext f
    exact init_layer_exact tm input T x f
  rw [he]
  rw [expr_run_exact,rowRun_nativeGeneral tm (verifierInput input x) _ T (by rw [verifier_input_length];omega)]
  rw [←native_final_accept_iff]
  unfold fieldBit encode pack
  cases h:(steps tm (initConfig tm (verifierInput input x)) T).state with
  | running q=>
    have hq:n≠q.val:=by omega
    simp [verifierInput] at h
    simp [stateCode,MachineState.isAccept,hq,h]
  | halted h'=>
    simp [verifierInput] at h
    cases h' <;> simp [stateCode,MachineState.isAccept,h]

end ATG.PaperIVVerifier1088
