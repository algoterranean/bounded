import ClockOutput3518
import ModelTerms3518
namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVGrammarBits
open ATG.BinaryPVCNCompiler (raw_bit_bool boolNum_true)
open ATG.CanonicalStrings ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def outP (P:Structure)(B T D:P.Carrier):P.Carrier:=value P prefixWord ![B,T,D]
def cap4 : Term 4:=capAt (.var 0) (.var 1) (.var 2) (.var 3)
def capP (P:Structure)(i B T D:P.Carrier):P.Carrier:=value P cap4 ![i,B,T,D]
def onP (P:Structure)(a j:P.Carrier):Prop:=P.func bitCode ![a,j]=smallOne P
def addrP (P:Structure)(t i j:P.Carrier):P.Carrier:=plus P (times P i (plus P t (smallOne P))) j
def areaP (P:Structure)(t d:P.Carrier):P.Carrier:=times P (plus P d (smallOne P)) (plus P t (smallOne P))

def areaOldT:Term 3:=mul (add (len (.var 2)) one) (add (len (.var 1)) one)

def shapeLaw:OpenFormula 3:=
  .and (.eq (len prefixWord) (add areaOldT one)) (bitTest prefixWord areaOldT)

theorem shape_sem (P:Structure)(B T D:P.Carrier):
    Holds P ![B,T,D] (embedOpen shapeLaw)↔
    L P (outP P B T D)=plus P (areaP P (L P T) (L P D)) (smallOne P)∧
      onP P (outP P B T D) (areaP P (L P T) (L P D)):=by
  change (value P (len prefixWord) ![B,T,D]=value P (add areaOldT one) ![B,T,D]∧
    value P (.app bitCode ![prefixWord,areaOldT]) ![B,T,D]=value P one ![B,T,D])↔_
  simp only [areaOldT,value_len,value_add,value_mul,value_bit,value_one]
  rfl

theorem shape_standard (x:Args 3):standardEval x shapeLaw:=by
  rw [←standard_open,args3_eta x,shape_sem]
  change (evalTerm prefixWord ![x 0,x 1,x 2]).size=((x 2).size+1)*((x 1).size+1)+1 ∧
    evalCode bitCode ![evalTerm prefixWord ![x 0,x 1,x 2],((x 2).size+1)*((x 1).size+1)]=1
  rw [←args3_eta x]
  exact ⟨prefixWord_length x,by rw [raw_bit_bool,boolNum_true,prefixWord_bit];exact ⟨by omega,Or.inl rfl⟩⟩

theorem shape_model {P:Structure}(HU:UOpen P)(B T D:P.Carrier):
    L P (outP P B T D)=plus P (areaP P (L P T) (L P D)) (smallOne P)∧
      onP P (outP P B T D) (areaP P (L P T) (L P D)):=
  (shape_sem P B T D).mp (HU shapeLaw shape_standard ![B,T,D])

def rowOut:Term 5:=substTerm ![.var 2,.var 3,.var 4] prefixWord
def rowCap:Term 5:=substTerm ![.var 0,.var 2,.var 3,.var 4] cap4
def rowAddr:Term 5:=add (mul (.var 0) (add (len (.var 3)) one)) (.var 1)
def rowLaw:OpenFormula 5:=
  .imp (.and (.le (.var 0) (len (.var 4))) (.le (.var 1) (len (.var 3))))
    (iffF (bitTest rowOut rowAddr) (.eq (.var 1) rowCap))

theorem rowOut_value (P:Structure)(i j B T D:P.Carrier):
    value P rowOut ![i,j,B,T,D]=outP P B T D:=by
  unfold rowOut outP;rw [value_subst]
  congr 1;funext k;fin_cases k <;>rfl

theorem rowCap_value (P:Structure)(i j B T D:P.Carrier):
    value P rowCap ![i,j,B,T,D]=capP P i B T D:=by
  unfold rowCap capP;rw [value_subst]
  congr 1;funext k;fin_cases k <;>rfl

theorem row_sem (P:Structure)(i j B T D:P.Carrier):
    Holds P ![i,j,B,T,D] (embedOpen rowLaw)↔
      (P.le i (L P D)→P.le j (L P T)→
        (onP P (outP P B T D) (addrP P (L P T) i j)↔j=capP P i B T D)):=by
  change ((P.le i (L P D)∧P.le j (L P T))→
    ((value P (.app bitCode ![rowOut,rowAddr]) ![i,j,B,T,D]=value P one ![i,j,B,T,D]→
      j=value P rowCap ![i,j,B,T,D])∧
    (j=value P rowCap ![i,j,B,T,D]→value P (.app bitCode ![rowOut,rowAddr]) ![i,j,B,T,D]=value P one ![i,j,B,T,D])))↔_
  rw [value_bit,value_one,rowOut_value,rowCap_value]
  simp only [rowAddr,value_add,value_mul,value_len,value_one,onP,addrP]
  constructor
  · intro h hi hj;exact ⟨(h ⟨hi,hj⟩).1,(h ⟨hi,hj⟩).2⟩
  · intro h hh;exact ⟨(h hh.1 hh.2).mp,(h hh.1 hh.2).mpr⟩

theorem row_standard (x:Args 5):standardEval x rowLaw:=by
  rw [←standard_open,args5_eta x,row_sem]
  intro hi hj
  unfold onP outP capP
  rw [standard_value,standard_value]
  change evalCode bitCode ![evalTerm prefixWord ![x 2,x 3,x 4],x 0*((x 3).size+1)+x 1]=1↔
    x 1=evalTerm cap4 ![x 0,x 2,x 3,x 4]
  rw [raw_bit_bool,boolNum_true,cap4,capAt_exact]
  change rawBit (x 0*((x 3).size+1)+x 1) (evalTerm prefixWord ![x 2,x 3,x 4]).bits↔
    x 1=PaperI.capped (x 2).size (x 3).size (min (x 0) (x 4).size)
  change x 0≤(x 4).size at hi
  change x 1≤(x 3).size at hj
  rw [Nat.min_eq_left hi]
  exact prefixWord_row ![x 2,x 3,x 4] (x 0) (x 1) hi hj

theorem row_model {P:Structure}(HU:UOpen P)(i j B T D:P.Carrier)
    (hi:P.le i (L P D))(hj:P.le j (L P T)):
    onP P (outP P B T D) (addrP P (L P T) i j)↔j=capP P i B T D:=
  (row_sem P i j B T D).mp (HU rowLaw row_standard ![i,j,B,T,D]) hi hj

#print axioms shape_sem
#print axioms shape_standard
#print axioms shape_model
#print axioms rowOut_value
#print axioms rowCap_value
#print axioms row_sem
#print axioms row_standard
#print axioms row_model
end
end G3510
