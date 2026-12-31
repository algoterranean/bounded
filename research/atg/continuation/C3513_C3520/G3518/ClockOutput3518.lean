import CapSelect3518
import Comprehension3510
namespace G3510
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVIteration
open ATG.BinaryPVSharpSearch1071 ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 3000000

def areaT:Term 3:=mul (succ (len (.var 2))) (succ (len (.var 1)))
def areaClock:Term 3:=clockTerm (.plus (.times (.plus (.input 2) .one) (.plus (.input 1) .one)) .one)
def rowIndex:Term 4:=divTerm (.var 0) (succ (len (.var 2)))
def colIndex:Term 4:=modTerm (.var 0) (succ (len (.var 2)))
def rowPred:Sharp 4:=.openF
  (.or (.eq (.var 0) (weaken areaT))
    (.and (.le rowIndex (len (.var 3)))
      (.eq colIndex (capAt rowIndex (.var 1) (.var 2) (.var 3)))))
def prefixWord:Term 3:=collect rowPred areaClock

theorem areaClock_exact (x:Args 3):(evalTerm areaClock x).size=
    ((x 2).size+1)*((x 1).size+1)+1:=by
  rw [areaClock,clock_exact];rfl

theorem rowPred_exact (x:Args 3)(k:Nat):
    standardEval (push k x) (OTest rowPred)↔
      k=((x 2).size+1)*((x 1).size+1)∨
        (k/((x 1).size+1)≤(x 2).size∧
          k%((x 1).size+1)=PaperI.capped (x 0).size (x 1).size (min (k/((x 1).size+1)) (x 2).size)):=by
  rw [test_standard]
  change Holds standardStructure (push k x)
    (embedOpen (.or (.eq (.var 0) (weaken areaT))
      (.and (.le rowIndex (len (.var 3)))
      (.eq colIndex (capAt rowIndex (.var 1) (.var 2) (.var 3))))))↔_
  rw [standard_open]
  change (k=evalTerm (weaken areaT) (push k x)∨
    (evalTerm rowIndex (push k x)≤(x 2).size∧
      evalTerm colIndex (push k x)=evalTerm (capAt rowIndex (.var 1) (.var 2) (.var 3)) (push k x)))↔_
  have he:evalTerm (weaken areaT) (push k x)=((x 2).size+1)*((x 1).size+1):=by
    rw [←standard_value,show push k x=extend k x from rfl,value_weaken,standard_value]
    rfl
  rw [he,capAt_exact,rowIndex,colIndex,divTerm_exact,modTerm_exact]
  rfl

theorem prefixWord_bit (x:Args 3)(k:Nat):
    rawBit k (evalTerm prefixWord x).bits↔k<((x 2).size+1)*((x 1).size+1)+1∧
      (k=((x 2).size+1)*((x 1).size+1)∨
        (k/((x 1).size+1)≤(x 2).size∧
          k%((x 1).size+1)=PaperI.capped (x 0).size (x 1).size (min (k/((x 1).size+1)) (x 2).size))):=by
  rw [prefixWord,collect_bit_standard,areaClock_exact,rowPred_exact]

theorem prefixWord_length (x:Args 3):(evalTerm prefixWord x).size=
    ((x 2).size+1)*((x 1).size+1)+1:=by
  have hu:=collect_bound_standard rowPred areaClock x
  rw [areaClock_exact] at hu
  let a:=((x 2).size+1)*((x 1).size+1)
  have hb:rawBit a (evalTerm prefixWord x).bits:=(prefixWord_bit x a).mpr ⟨by omega,Or.inl rfl⟩
  have hlt:=rawBit_lt hb
  rw [Nat.size_eq_bits_len] at hlt
  change (evalTerm prefixWord x).size≤a+1 at hu
  omega

theorem prefixWord_row (x:Args 3)(i j:Nat)(hi:i≤(x 2).size)(hj:j≤(x 1).size):
    rawBit (i*((x 1).size+1)+j) (evalTerm prefixWord x).bits↔
      j=PaperI.capped (x 0).size (x 1).size i:=by
  let w:=(x 1).size+1
  have hwl:0<w:=by omega
  have hjw:j<w:=by omega
  have hlt:i*w+j<((x 2).size+1)*w:=by
    have h1:i*w+j<(i+1)*w:=by rw [Nat.add_mul,Nat.one_mul];omega
    exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ (by omega))
  have hd:(i*w+j)/w=i:=by rw [Nat.mul_comm i w,Nat.mul_add_div hwl,Nat.div_eq_of_lt hjw,Nat.add_zero]
  have hm:(i*w+j)%w=j:=by rw [Nat.mul_comm i w,Nat.mul_add_mod,Nat.mod_eq_of_lt hjw]
  rw [prefixWord_bit]
  change (i*w+j<((x 2).size+1)*w+1∧
    (i*w+j=((x 2).size+1)*w∨((i*w+j)/w≤(x 2).size∧
      (i*w+j)%w=PaperI.capped (x 0).size (x 1).size (min ((i*w+j)/w) (x 2).size))))↔_
  rw [hd,hm,Nat.min_eq_left hi]
  simp [Nat.ne_of_lt hlt,hi,show i*w+j<((x 2).size+1)*w+1 from by omega]

#print axioms areaClock_exact
#print axioms rowPred_exact
#print axioms prefixWord_bit
#print axioms prefixWord_length
#print axioms prefixWord_row
end
end G3510
