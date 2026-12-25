import PaperIVCompilerPack1090
import PaperIVCountingInput1088

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080 ATG.PaperIVCounting1088 ATG.PaperIVSeries1082.Word ATG.PaperIVCoordinate1087 ATG.PaperIVBalanced1087

/-- Gate tag and address tokens, precisely the three fields of the
existing strict binary circuit schema, with zeros in unused fields. -/
def gateTokens : UGate→List U
  | .zero=>[u 0,u 0,u 0]
  | .one=>[u 1,u 0,u 0]
  | .copy a=>[u 2,a,u 0]
  | .neg a=>[u 3,a,u 0]
  | .xor a b=>[u 4,a,b]
  | .and a b=>[u 5,a,b]

theorem gateTokens_exact {n i:Nat} (g:Op (Fin n⊕Fin i)) :
    gateTokens (tokenGate g)=(List.ofFn (fun j:Fin 3=>u (codeField (encodeGate g) j))) := by
  cases g <;> simp [gateTokens,tokenGate,mapOp,List.ofFn_succ,codeField,encodeGate,triple]

def packFields (W:U):List U→PackRun
  | []=>⟨[],1⟩
  | x::xs=>let a:=packU W x
           let b:=packFields W xs
           ⟨a.bits++b.bits,a.ticks+b.ticks+1⟩

theorem packFields_exact (W:Nat) (xs:List Nat) (h:∀ x∈xs,x<2^W) :
    (packFields (u W) (xs.map u)).bits=xs.flatMap (word W) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.map_cons,packFields,List.flatMap_cons]
    rw [(packU_exact W x (h x (by simp))).1,ih (fun x hx=>h x (by simp [hx]))]

theorem packFields_cost (W B:Nat) (xs:List Nat) (h:∀ x∈xs,x≤B) (hB:B<2^W) :
    (packFields (u W) (xs.map u)).ticks≤1+xs.length*(W+2+B*(W+2)) := by
  induction xs with
  | nil=>simp [packFields]
  | cons x xs ih=>
    have hx:=h x (by simp)
    have hp: x<2^W:=hx.trans_lt hB
    have ht:=ih (fun x hx=>h x (by simp [hx]))
    simp only [List.map_cons,packFields,(packU_exact W x hp).2,List.length_cons,Nat.add_mul,Nat.one_mul]
    have hm:=Nat.mul_le_mul_right (W+2) hx
    omega

def allGateTokens (rows:List UGate):List U := rows.flatMap gateTokens

end ATG.PaperIVCompiler1090
