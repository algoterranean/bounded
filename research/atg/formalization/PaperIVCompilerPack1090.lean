import PaperIVCompilerRepeat1090
import PaperIVCoordinateBitSteps1088

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVCoordinate1088 ATG.PaperIVSeries1082.Word ATG.BinaryPVCut

structure PackRun where
  bits:List Bool
  ticks:Nat

/-- Width is a literal unary token. The zero register is a tape of
false bits. Each input unary cell causes a full finite-carry ripple pass,
adding one; it does not invoke arithmetic on an unbounded integer. -/
def packAux (zero:List Bool) : U→PackRun
  | []=>⟨zero,zero.length+1⟩
  | _::xs=>let r:=packAux zero xs
           let z:=addPass r.bits zero true
           ⟨z.bits,r.ticks+z.ticks+1⟩

def packU (width x:U):PackRun :=
  packAux (width.map (fun _=>false)) x

theorem packAux_exact (W x:Nat) (h:x<2^W) :
    (packAux (List.replicate W false) (u x)).bits=word W x ∧
    (packAux (List.replicate W false) (u x)).ticks=W+1+x*(W+2) := by
  have hz:List.replicate W false=word W 0 := by
    clear h x
    induction W with
    | zero=>rfl
    | succ W ih=>simp [List.replicate_succ,word,ih]
  have hd:decodeBits (List.replicate W false)=0 := by
    rw [hz,decode_word]; simp
  induction x with
  | zero=>simp [u,packAux,hz,word_length]
  | succ x ih=>
    obtain ⟨hb,ht⟩:=ih (by omega)
    let r:=packAux (List.replicate W false) (u x)
    have heq:r.bits.length=(List.replicate W false).length:=by
      rw [show r.bits=word W x from hb]; simp [word_length]
    obtain ⟨hl,hc,he⟩:=addPass_exact r.bits (List.replicate W false) true heq
    have hdec:decodeBits r.bits=x:=by rw [show r.bits=word W x from hb,decode_word_exact W x (by omega)]
    rw [hdec,hd] at he
    have hcarry:(addPass r.bits (List.replicate W false) true).carry=false := by
      cases hc':(addPass r.bits (List.replicate W false) true).carry with
      | false=>rfl
      | true=>
        rw [hc'] at he
        simp only [Bool.toNat_true,Nat.mul_one] at he
        rw [heq,List.length_replicate] at he
        omega
    have hval:decodeBits (addPass r.bits (List.replicate W false) true).bits=x+1:=by
      rw [hcarry] at he
      simp at he
      omega
    have hlen:(addPass r.bits (List.replicate W false) true).bits.length=W:=by
      rw [hl,heq,List.length_replicate]
    have hbits:(addPass r.bits (List.replicate W false) true).bits=word W (x+1):=by
      have hr:=repack_exact (addPass r.bits (List.replicate W false) true).bits
      rw [hlen,hval] at hr
      exact hr.symm
    change (packAux (List.replicate W false) (()::u x)).bits=_ ∧ _
    simp only [packAux]
    change (addPass r.bits (List.replicate W false) true).bits=word W (x+1) ∧
      r.ticks+(addPass r.bits (List.replicate W false) true).ticks+1=W+1+(x+1)*(W+2)
    rw [hbits,show r.ticks=W+1+x*(W+2) from ht,hc,heq,List.length_replicate]
    simp [Nat.add_mul]; omega

theorem packU_exact (W x:Nat) (h:x<2^W) :
    (packU (u W) (u x)).bits=word W x ∧
    (packU (u W) (u x)).ticks=W+1+x*(W+2) := by
  simpa [packU,u] using packAux_exact W x h

end ATG.PaperIVCompiler1090
