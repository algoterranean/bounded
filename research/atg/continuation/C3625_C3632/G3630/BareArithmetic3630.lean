import BareLogic3630
namespace G3630
open G3510 ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms
noncomputable section
set_option maxHeartbeats 4000000

theorem subAdd {n m:Nat}(s:Sub n m)(a b:Term n):
    substTerm s (add a b)=add (substTerm s a) (substTerm s b):=binary_sub3630 s .add a b
theorem subMul {n m:Nat}(s:Sub n m)(a b:Term n):
    substTerm s (mul a b)=mul (substTerm s a) (substTerm s b):=binary_sub3630 s .mul a b
theorem subMs {n m:Nat}(s:Sub n m)(a b:Term n):
    substTerm s (ms a b)=ms (substTerm s a) (substTerm s b):=binary_sub3630 s .msp a b
theorem subSucc {n m:Nat}(s:Sub n m)(a:Term n):
    substTerm s (succ a)=succ (substTerm s a):=rfl

theorem zeroLe {n:Nat}(a:Term n):Derives [] (.le z a):=by
  have h:=base_inst3630 (.le z x) (by simp [basic12]) (![a,a]:Sub 2 n)
  simpa only [openSub,embedOpen,sub_zero3622,substTerm,x] using h

theorem succOrder {n:Nat}(a b:Term n):
    Derives [] (.and (.imp (.le (succ b) a) (.and (.le b a) (.not (.eq b a))))
      (.imp (.and (.le b a) (.not (.eq b a))) (.le (succ b) a))) :=by
  have h:=base_inst3630 (iffF (.le (succ y) x) (.and (.le y x) (.not (.eq y x)))) (by simp [basic12]) (![a,b]:Sub 2 n)
  simpa only [iffF,openSub,embedOpen,subSucc,substTerm,x,y] using h

theorem addZero {n:Nat}(a:Term n):Derives [] (.eq (add a z) a):=by
  have h:=base_inst3630 (.eq (add x z) x) (by simp [basic12]) (![a,a]:Sub 2 n)
  simpa only [openSub,embedOpen,subAdd,sub_zero3622,substTerm,x] using h

theorem addSucc {n:Nat}(a b:Term n):Derives [] (.eq (add a (succ b)) (succ (add a b))):=by
  have h:=base_inst3630 (.eq (add x (succ y)) (succ (add x y))) (by simp [basic12]) (![a,b]:Sub 2 n)
  simpa only [openSub,embedOpen,subAdd,subSucc,substTerm,x,y] using h

theorem mulZero {n:Nat}(a:Term n):Derives [] (.eq (mul a z) z):=by
  have h:=base_inst3630 (.eq (mul x z) z) (by simp [basic12]) (![a,a]:Sub 2 n)
  simpa only [openSub,embedOpen,subMul,sub_zero3622,substTerm,x] using h

theorem mulSucc {n:Nat}(a b:Term n):Derives [] (.eq (mul a (succ b)) (add (mul a b) a)):=by
  have h:=base_inst3630 (.eq (mul x (succ y)) (add (mul x y) x)) (by simp [basic12]) (![a,b]:Sub 2 n)
  simpa only [openSub,embedOpen,subMul,subAdd,subSucc,substTerm,x,y] using h

theorem msZero {n:Nat}(a:Term n):Derives [] (.eq (ms a z) a):=by
  have h:=base_inst3630 (.eq (ms x z) x) (by simp [basic12]) (![a,a]:Sub 2 n)
  simpa only [openSub,embedOpen,subMs,sub_zero3622,substTerm,x] using h

theorem parity {n:Nat}(a:Term n):Derives [] (.or
    (.eq a (mul two (ms a one))) (.eq a (succ (mul two (ms a one))))) :=by
  have h:=base_inst3630
      (.or (.eq (ms x y) (mul two (ms x (succ y))))
        (.eq (ms x y) (succ (mul two (ms x (succ y)))))) (by simp [basic12]) (![a,z]:Sub 2 n)
  have hh:Derives [] (.or (.eq (ms a z) (mul two (ms a one)))
    (.eq (ms a z) (succ (mul two (ms a one))))):=by
    simpa only [openSub,embedOpen,subMs,subMul,subSucc,subTwo,substTerm,x,y] using h
  apply Derives.orE hh
  · exact Derives.orL (eqTrans (eqSym (bareWeak (msZero a))) (Derives.hyp (by simp)))
  · exact Derives.orR (eqTrans (eqSym (bareWeak (msZero a))) (Derives.hyp (by simp)))

theorem notOneLeZero (n:Nat):Derives [] (.not (.le (one:Term n) z)):=by
  apply Derives.notI
  have h:Derives [.le (one:Term n) z] (.le one z):=Derives.hyp (by simp)
  have hk:=Derives.impE (Derives.andL (bareWeak (succOrder (z:Term n) z))) h
  exact Derives.notE (Derives.andR hk) (Derives.eqRefl z)

theorem oneNeZero (n:Nat):Derives [] (.not (.eq (one:Term n) z)):=by
  apply Derives.notI
  have h:Derives [.eq (one:Term n) z] (.eq one z):=Derives.hyp (by simp)
  have hl:=leReplaceL (eqSym h) (bareWeak (zeroLe (z:Term n)))
  exact Derives.notE (bareWeak (notOneLeZero n)) hl

theorem zeroNeOne (n:Nat):Derives [] (.not (.eq (z:Term n) one)):=by
  apply Derives.notI
  exact Derives.notE (bareWeak (oneNeZero n)) (eqSym (Derives.hyp (by simp)))

theorem oneLeOne (n:Nat):Derives [] (.le (one:Term n) one):=
  Derives.impE (Derives.andR (succOrder (one:Term n) z)) (Derives.andI (zeroLe one) (zeroNeOne n))

theorem twoNeZero (n:Nat):Derives [] (.not (.eq (two:Term n) z)):=by
  apply Derives.notI
  have h:Derives [.eq (two:Term n) z] (.eq two z):=Derives.hyp (by simp)
  have hl:=leReplaceL (eqSym h) (bareWeak (zeroLe (z:Term n)))
  have hh:=Derives.impE (Derives.andL (bareWeak (succOrder (z:Term n) one))) hl
  exact Derives.notE (bareWeak (notOneLeZero n)) (Derives.andL hh)

#print axioms zeroLe
#print axioms succOrder
#print axioms addZero
#print axioms addSucc
#print axioms mulZero
#print axioms mulSucc
#print axioms msZero
#print axioms parity
#print axioms notOneLeZero
#print axioms oneNeZero
#print axioms zeroNeOne
#print axioms oneLeOne
#print axioms twoNeZero
end
end G3630
