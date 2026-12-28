import PaperIVMCVPAssembly1096

namespace ATG.PaperIVMCVPRowSyntax1097
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIVMCVPChartRead1096 ATG.PaperIVMCVPProjection1096 ATG.PaperIVMCVPAssembly1096
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def accE (g z x t:E):E := add (succ (blockE g z x)) (mul (numeral 3) t)
def predE (g z x b:E):P :=
  or (and (eq z zero) (eq b (initE x)))
    (existsN z fun p=>and (eq (succ p) z) (eq b (finalE g p x)))
def edgeE (z x t:E):P := bit (pairE (pairE z t) x) 0
def maskE (g z x t b:E)(mode:Bool):P :=
  or (and (edgeE z x t) (predE g z t b))
    (and (PaperI.NativeFormula.not (edgeE z x t)) (eq b (if mode then zero else one)))
def kindE (z x:E):P := bit (pairE (succ z) x) 1
def tagE (p:P)(tag:E):P :=
  or (and p (eq tag one)) (and (PaperI.NativeFormula.not p) (eq tag zero))

def andRowE (g z x t j k a b tag:E):P :=
  and (eq tag one)
    (or (and (eq j zero) (and (eq a (accE g z x t)) (maskE g z x t b true)))
      (and (PaperI.NativeFormula.not (eq j zero)) (and (eq a k) (eq b zero))))
def orRowE (g z x t j a b tag:E):P :=
  or (and (or (and (eq j zero) (eq tag zero)) (and (eq j one) (eq tag one)))
      (and (eq a (accE g z x t)) (maskE g z x t b false)))
    (and (eq j (numeral 2)) (and (eq tag zero)
      (and (eq a (succ (accE g z x t))) (eq b (succ (succ (accE g z x t)))))))

def zeroRowE (k a b tag:E):P :=
  and (eq k zero) (and (eq a zero) (and (eq b zero) (eq tag zero)))
def initRowE (g k a b tag:E):P :=
  existsN g fun x=>and (lt x g) (and (eq k (add one x))
    (and (eq a zero) (and (eq b zero) (tagE (bit x 2) tag))))
def startRowE (g d k a b tag:E):P :=
  existsN d fun z=>and (lt z d) (existsN g fun x=>and (lt x g)
    (and (eq k (blockE g z x)) (and (eq a zero) (and (eq b zero) (tagE (kindE z x) tag)))))
def stepRowE (g d k a b tag:E):P :=
  existsN d fun z=>and (lt z d) (existsN g fun x=>and (lt x g)
    (existsN g fun t=>and (lt t g) (existsN (numeral 2) fun j=>
      and (eq k (add (accE g z x t) j))
        (or (and (kindE z x) (andRowE g z x t j k a b tag))
          (and (PaperI.NativeFormula.not (kindE z x)) (orRowE g z x t j a b tag))))))
def rowRelE (g d k a b c tag:E):P :=
  and (eq c (succ k)) (or (zeroRowE k a b tag) (or (initRowE g k a b tag)
    (or (startRowE g d k a b tag) (stepRowE g d k a b tag))))

def TagMatches (M:Model)(p:Prop)(tag:M.Num):Prop :=
  (p∧tag=M.one)∨(¬p∧tag=M.zero)
def AndRow (M:Model)(E:M.Str)(g z x t j k a b tag:M.Num):Prop :=
  tag=M.one∧((j=M.zero∧a=accAddr M g z x t∧MaskedWire M E g z x t b true)∨
    (j≠M.zero∧a=k∧b=M.zero))
def OrRow (M:Model)(E:M.Str)(g z x t j a b tag:M.Num):Prop :=
  (((j=M.zero∧tag=M.zero)∨(j=M.one∧tag=M.one))∧
    a=accAddr M g z x t∧MaskedWire M E g z x t b false)∨
  (j=nv M 2∧tag=M.zero∧a=suc M (accAddr M g z x t)∧b=suc M (suc M (accAddr M g z x t)))

def LayerRow (M:Model)(E G I:M.Str)(g d k a b c tag:M.Num):Prop :=
  c=suc M k∧
    ((k=M.zero∧a=M.zero∧b=M.zero∧tag=M.zero)∨
      (∃ x,strict M x g∧k=M.add M.one x∧a=M.zero∧b=M.zero∧TagMatches M (M.bit x I) tag)∨
      (∃ z,strict M z d∧∃ x,strict M x g∧k=blockM M g z x∧a=M.zero∧b=M.zero∧
        TagMatches M (M.bit (pairM M (suc M z) x) G) tag)∨
      (∃ z,strict M z d∧∃ x,strict M x g∧∃ t,strict M t g∧∃ j,M.le j (nv M 2)∧
        k=M.add (accAddr M g z x t) j∧
        ((M.bit (pairM M (suc M z) x) G∧AndRow M E g z x t j k a b tag)∨
         (¬M.bit (pairM M (suc M z) x) G∧OrRow M E g z x t j a b tag))))

def dataEnv {M:Model}(E G I:M.Str):SEnv M:=fun i=>if i=0 then E else if i=1 then G else I

theorem row_rel_semantics (M:Model)(n:NEnv M)(E G I:M.Str):
    Eval M n (dataEnv E G I) ((rowRelE (free 0) (free 1) (free 2) (free 3) (free 4) (free 5) (free 6)) 0)↔
      LayerRow M E G I (n 0) (n 1) (n 2) (n 3) (n 4) (n 5) (n 6) :=by
  simp [rowRelE,zeroRowE,initRowE,startRowE,stepRowE,LayerRow,TagMatches,tagE,AndRow,andRowE,OrRow,orRowE,accE,accAddr,predE,PrevWire,maskE,MaskedWire,
    edgeE,edgeBit,kindE,spanE,blockE,initE,finalE,spanM,blockM,initM,finalM,
    dataEnv,free,zero,one,add,mul,succ,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,existsN,Eval,evalTerm,push,pairE,pairT_model,evalNatTerm_generic,numeral,nv,strict,suc,←and_assoc]

#print axioms row_rel_semantics
end ATG.PaperIVMCVPRowSyntax1097
