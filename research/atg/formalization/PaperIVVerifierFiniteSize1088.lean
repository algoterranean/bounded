import PaperIVVerifierInitCircuit1088

/-! Explicit finite Boolean representation of every tableau row, and
polynomial network size including the initial certificate input layer.
There are no unspecified padding bits in the actual row encoding. -/
namespace ATG.PaperIVVerifier1088
open PNP.TM PNP.Strings

theorem encode_injective {n B:Nat} (A C:Row n B) (h:encode A=encode C) : A=C := by
  have hs:=congrArg BoolRow.state h
  have hh:=congrArg BoolRow.head h
  have hl:=congrArg BoolRow.left h
  have hr:=congrArg BoolRow.right h
  have hstate:A.state=C.state := by
    let t:Fin (n+2):=⟨stateCode A.state,state_code_bound A.state⟩
    have he:=congrFun hs t
    change decide (t.val=stateCode A.state)=decide (t.val=stateCode C.state) at he
    have ht:decide (t.val=stateCode A.state)=true:=by simp [t]
    rw [ht] at he
    apply state_code_inj
    exact of_decide_eq_true he.symm
  have hhead:A.head=C.head := by
    have he:=congrFun hh A.head
    change decide (A.head=A.head)=decide (A.head=C.head) at he
    simp only [decide_true] at he
    exact of_decide_eq_true he.symm
  have hleft:A.left=C.left := by
    funext i
    have he:=congrFun (congrFun hl i) (A.left i)
    change decide (A.left i=A.left i)=decide (A.left i=C.left i) at he
    simp only [decide_true] at he
    exact of_decide_eq_true he.symm
  have hright:A.right=C.right := by
    funext i
    have he:=congrFun (congrFun hr i) (A.right i)
    change decide (A.right i=A.right i)=decide (A.right i=C.right i) at he
    simp only [decide_true] at he
    exact of_decide_eq_true he.symm
  cases A;cases C;simp_all

def rowWord {n B:Nat} (R:Row n B):List Bool := (fields n B).map (fieldBit (encode R))

theorem row_word_length {n B:Nat} (R:Row n B) : (rowWord R).length=n+6+10*(B+1) := by
  simp [rowWord,fields_length]

theorem row_word_injective {n B:Nat} (A C:Row n B) (h:rowWord A=rowWord C) : A=C := by
  have he (f:Field n B) : fieldBit (encode A) f=fieldBit (encode C) f := by
    obtain ⟨i,hi,hf⟩:=List.mem_iff_getElem.mp (field_mem n B f)
    unfold rowWord at h
    have hh:=congrArg (fun l:List Bool=>l[i]?) h
    change ((fields n B).map (fieldBit (encode A)))[i]?=((fields n B).map (fieldBit (encode C)))[i]? at hh
    rw [List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem hi] at hh
    simpa [hf] using hh
  apply encode_injective
  exact bool_row_ext _ _ (funext fun t=>he (.state t)) (funext fun s=>he (.head s))
    (funext fun i=>funext fun a=>he (.left i a)) (funext fun i=>funext fun a=>he (.right i a))

def initNodes {n:Nat} (tm:TM n) (input:BitString) (d T:Nat) : Nat :=
    ((fields n (2*input.length+2+d+T)).map (fun f=>(initLayerExpr tm input d T f).size)).sum

theorem init_nodes_bound {n:Nat} (tm:TM n) (input:BitString) (d T:Nat) :
    initNodes tm input d T≤2*(n+6+10*(2*input.length+2+d+T+1)) := by
  have hh (fs:List (Field n (2*input.length+2+d+T))) :
      (fs.map (fun f=>(initLayerExpr tm input d T f).size)).sum≤2*fs.length := by
    induction fs with
    | nil=>simp
    | cons f fs ih=>
      have h:=init_layer_size tm input d T f
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
  unfold initNodes
  rw [←fields_length]
  exact hh _

def verifierNodes {n:Nat} (tm:TM n) (input:BitString) (d T:Nat) : Nat :=
  initNodes tm input d T+circuitNodes (B:=2*input.length+2+d+T) tm T

theorem verifier_nodes_bound {n:Nat} (tm:TM n) (input:BitString) (d T:Nat) :
    verifierNodes tm input d T≤
      2*(n+6+10*(2*input.length+2+d+T+1))+
      T*(n+6+10*(2*input.length+2+d+T+1))*(12+40*n) := by
  exact Nat.add_le_add (init_nodes_bound tm input d T) (circuit_nodes_bound tm T)

end ATG.PaperIVVerifier1088
