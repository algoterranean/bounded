import LengthInd3646
namespace G3646
open G3510 G3630 G3638
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms
noncomputable section
set_option maxHeartbeats 4000000

theorem succ_not_self3646 {n:Nat}(a:Term n):Derives [] (.not (.le (succ a) a)):=by
  apply Derives.notI
  have h:Derives [.le (succ a) a] (.le (succ a) a):=Derives.hyp (by simp)
  exact Derives.notE (Derives.andR (Derives.impE (Derives.andL (bareWeak (succOrder a a))) h)) (Derives.eqRefl _)

def monoForm3646 {n:Nat}(a b:Term n):Form n:=.imp (.le a b) (.le a (succ b))
def monoOpen3646:OpenFormula 2:=.imp (.le (.var 0) (.var 1)) (.le (.var 0) (succ (.var 1)))

-- The step of ordinary order monotonicity is pure logic/arithmetic;
-- only its arbitrary numeric induction was stronger. Here length-rule
-- induction is used only with actual carrier input.
theorem monoStep3646 {n:Nat}(a b:Term n):
    Derives [] (.imp (monoForm3646 a b) (monoForm3646 (succ a) b)):=by
  apply Derives.impI;apply Derives.impI
  let Γ:List (Form n):=[.le (succ a) b,monoForm3646 a b]
  have h:Derives Γ (.le (succ a) b):=Derives.hyp (by simp [Γ])
  have hi:Derives Γ (monoForm3646 a b):=Derives.hyp (by simp [Γ])
  have hl:=Derives.andL (Derives.impE (Derives.andL (bareWeak (succOrder b a))) h)
  have hm:=Derives.impE hi hl
  apply Derives.impE (Derives.andR (bareWeak (succOrder (succ b) a)))
  apply Derives.andI hm
  apply Derives.notI
  have he:Derives (.eq a (succ b)::Γ) (.eq a (succ b)):=Derives.hyp (by simp)
  exact Derives.notE (bareWeak (succ_not_self3646 b)) (leReplaceL he (weakCons _ hl))

theorem monoLength3646 {n:Nat}(t b:Term n):
    Derives [] (monoForm3646 (len t) b):=by
  have hb:Derives [] (instanceOf (embedOpen monoOpen3646) z):=by
    change Derives [] (monoForm3646 (z:Term 1) (.var 0))
    apply Derives.impI;exact bareWeak (zeroLe _)
  have hs:Derives [] (.imp (At3646 monoOpen3646 (len (.var 0))) (At3646 monoOpen3646 (succ (len (.var 0))))):=
    monoStep3646 (len (.var 0:Term 2)) (.var 1)
  exact lengthInd_instance3646 monoOpen3646 t (fun _=>b) hb hs

def reflOpen3646:OpenFormula 1:=.le (.var 0) (.var 0)
theorem reflSuccLengthStep3646 {n:Nat}(t:Term n):
    Derives [] (.imp (.le (len t) (len t)) (.le (succ (len t)) (succ (len t)))):=by
  apply Derives.impI
  let a:=len t
  have h:Derives [.le a a] (.le a a):=Derives.hyp (by simp)
  have hm:=Derives.impE (bareWeak (monoLength3646 t a)) h
  apply Derives.impE (Derives.andR (bareWeak (succOrder (succ a) a)))
  apply Derives.andI hm
  apply Derives.notI
  have he:Derives [.eq a (succ a),.le a a] (.eq a (succ a)):=Derives.hyp (by simp)
  exact Derives.notE (bareWeak (succ_not_self3646 a)) (leReplaceL he (weakCons _ h))

theorem reflLength3646 {n:Nat}(t:Term n):Derives [] (.le (len t) (len t)):=by
  exact lengthInd_instance3646 reflOpen3646 t Fin.elim0 (zeroLe (z:Term 0))
    (reflSuccLengthStep3646 (.var 0:Term 1))

theorem reflSuccLength3646 {n:Nat}(t:Term n):Derives [] (.le (succ (len t)) (succ (len t))):=
  Derives.impE (reflSuccLengthStep3646 t) (reflLength3646 t)

def leftZeroOpen3646:OpenFormula 1:=.eq (add z (.var 0)) (.var 0)

theorem leftZeroStep3646 {n:Nat}(a:Term n):
    Derives [] (.imp (.eq (add z a) a) (.eq (add z (succ a)) (succ a))) :=by
  apply Derives.impI
  have h:Derives [.eq (add z a) a] (.eq (add z a) a):=Derives.hyp (by simp)
  exact eqTrans (bareWeak (addSucc z a)) (unary_congr .succ h)

theorem leftZeroLength3646 {n:Nat}(t:Term n):Derives [] (.eq (add z (len t)) (len t)):=by
  have hb:Derives [] (instanceOf (embedOpen leftZeroOpen3646) z):=by
    simp only [instanceOf,embedOpen,leftZeroOpen3646,subst,subAdd,sub_zero3622,substTerm]
    exact addZero (z:Term 0)
  have hs:Derives [] (.imp (At3646 leftZeroOpen3646 (len (.var 0))) (At3646 leftZeroOpen3646 (succ (len (.var 0))))):=by
    simp only [At3646,leftZeroOpen3646,openSub,embedOpen,subAdd,sub_zero3622,substTerm,head3646]
    exact leftZeroStep3646 (len (.var 0:Term 1))
  have h:=lengthInd_instance3646 leftZeroOpen3646 t Fin.elim0 hb hs
  simpa only [leftZeroOpen3646,openSub,embedOpen,subAdd,sub_zero3622,substTerm] using h

theorem leftZeroSuccLength3646 {n:Nat}(t:Term n):
    Derives [] (.eq (add z (succ (len t))) (succ (len t))) :=
  Derives.impE (leftZeroStep3646 (len t)) (leftZeroLength3646 t)

#print axioms monoStep3646
#print axioms monoLength3646
#print axioms reflSuccLengthStep3646
#print axioms reflLength3646
#print axioms reflSuccLength3646
#print axioms leftZeroLength3646
#print axioms leftZeroSuccLength3646
end
end G3646
