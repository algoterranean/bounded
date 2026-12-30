import Numeral2725
namespace ATG.PAResearch.L2725
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2589 ATG.PAResearch.L2709 ATG.PAResearch.L2669
open ATG.PAResearch.L2717
open Arithmetic (feval teval push)
set_option maxHeartbeats 4000000

def eqCodeT (s t:PATerm):PATerm:=.mul (PATerm.numeral 5) (ATG.PAResearch.L2717.pairT s t)
def addCodeT (s t:PATerm):PATerm:=.add (eqCodeT s t) (PATerm.numeral 3)
def mulCodeT (s t:PATerm):PATerm:=.add (eqCodeT s t) (PATerm.numeral 4)
def eqCodeM (A:Arithmetic)(s t:A.α):A.α:=A.mul (numM A 5) (pairM A s t)
def addCodeM (A:Arithmetic)(s t:A.α):A.α:=A.add (eqCodeM A s t) (numM A 3)
def mulCodeM (A:Arithmetic)(s t:A.α):A.α:=A.add (eqCodeM A s t) (numM A 4)
def zeroCodeT:PATerm:=oneT
def zeroCodeM (A:Arithmetic):A.α:=A.succ A.zero
theorem eqCode_eval (A:Arithmetic)(ρ:A.Env)(s t:PATerm):
    teval A ρ (eqCodeT s t)=eqCodeM A (teval A ρ s) (teval A ρ t):=rfl

-- Codes of actual fixed Peano axiom instances and reflexivity.
-- Env [v,u,x,y,c], where NumRel x u and NumRel y v.
def reflCodeT (u:PATerm):PATerm:=eqCodeT u u
def add0CodeT (u:PATerm):PATerm:=eqCodeT (addCodeT u zeroCodeT) u
def mul0CodeT (u:PATerm):PATerm:=eqCodeT (mulCodeT u zeroCodeT) zeroCodeT
def ne0CodeT (u:PATerm):PATerm:=negT (eqCodeT (succCodeT u) zeroCodeT)
def ne0RevCodeT (u:PATerm):PATerm:=negT (eqCodeT zeroCodeT (succCodeT u))
def injCodeT (u v:PATerm):PATerm:=impT (eqCodeT (succCodeT u) (succCodeT v)) (eqCodeT u v)
def addSCodeT (u v:PATerm):PATerm:=eqCodeT (addCodeT u (succCodeT v)) (succCodeT (addCodeT u v))
def mulSCodeT (u v:PATerm):PATerm:=eqCodeT (mulCodeT u (succCodeT v)) (addCodeT (mulCodeT u v) u)

def arithmeticCodes (u v:PATerm):List PATerm:=
  [reflCodeT u,add0CodeT u,mul0CodeT u,ne0CodeT u,ne0RevCodeT u,injCodeT u v,addSCodeT u v,mulSCodeT u v]
def codeUnionD (c:PATerm):List PATerm→DFormula
  | []=>.neg (.eq .zero .zero)
  | x::xs=>dor (.eq c x) (codeUnionD c xs)
def codeUnionSigma (c:PATerm)(xs:List PATerm):Sigma (codeUnionD c xs):=by
  induction xs with
  | nil=>exact sigma_of_bounded (.neg (.eq _ _))
  | cons x xs ih=>exact sigma_or (sigma_of_bounded (.eq _ _)) ih

theorem codeUnion_model (A:Arithmetic)(ρ:A.Env)(c:PATerm)(xs:List PATerm):
    feval A ρ (codeUnionD c xs)↔∃x∈xs,teval A ρ c=teval A ρ x:=by
  induction xs with
  | nil=>simp [codeUnionD,Arithmetic.feval]
  | cons x xs ih=>simp [codeUnionD,Arithmetic.dor_eval,ih,Arithmetic.feval]

def arithLeafD:DFormula:=.ex (.ex (.ex (.ex (dand
  (numeralAt (.var 2) (.var 1))
  (dand (numeralAt (.var 3) (.var 0))
    (codeUnionD (.var 4) (arithmeticCodes (.var 1) (.var 0))))))))
def arithLeafSigma:Sigma arithLeafD:=sigma_ex (sigma_ex (sigma_ex (sigma_ex
  (sigma_and (numeralAtSigma _ _) (sigma_and (numeralAtSigma _ _) (codeUnionSigma _ _))))))

def arithCodesM (A:Arithmetic)(u v:A.α):List A.α:=
  [eqCodeM A u u, eqCodeM A (addCodeM A u (zeroCodeM A)) u,
   eqCodeM A (mulCodeM A u (zeroCodeM A)) (zeroCodeM A),
   negM A (eqCodeM A (succCodeM A u) (zeroCodeM A)),
   negM A (eqCodeM A (zeroCodeM A) (succCodeM A u)),
   impM A (eqCodeM A (succCodeM A u) (succCodeM A v)) (eqCodeM A u v),
   eqCodeM A (addCodeM A u (succCodeM A v)) (succCodeM A (addCodeM A u v)),
   eqCodeM A (mulCodeM A u (succCodeM A v)) (addCodeM A (mulCodeM A u v) u)]
def ArithLeafRel (A:Arithmetic.{0})(P:ModelsPA A)(c:A.α):Prop:=
  ∃x y u v,NumRel A P x u∧NumRel A P y v∧c∈arithCodesM A u v

theorem arithLeaf_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ arithLeafD↔ArithLeafRel A P (ρ 0):=by
  change (∃y x u v,feval A (push v (push u (push x (push y ρ)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,numeralAt_model A P,codeUnion_model]
  change (∃y x u v,NumRel A P x u∧NumRel A P y v∧
      ∃t∈arithmeticCodes (.var 1) (.var 0),ρ 0=teval A (push v (push u (push x (push y ρ)))) t)↔_
  have he (x y u v:A.α):(arithmeticCodes (.var 1) (.var 0)).map
      (fun t=>teval A (push v (push u (push x (push y ρ)))) t)=arithCodesM A u v:=rfl
  constructor
  · rintro ⟨y,x,u,v,h1,h2,⟨t,ht,heq⟩⟩
    refine ⟨x,y,u,v,h1,h2,?_⟩
    rw [←he x y u v,heq]
    exact List.mem_map_of_mem ht
  · rintro ⟨x,y,u,v,h1,h2,hh⟩
    rw [←he x y u v] at hh
    obtain ⟨t,ht,heq⟩:=List.mem_map.mp hh
    exact ⟨y,x,u,v,h1,h2,t,ht,heq.symm⟩

theorem numeral_lift (n:Nat):liftT (PATerm.numeral n)=PATerm.numeral n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg PATerm.succ ih

theorem numeral_subst (s:TS)(n:Nat):substT s (PATerm.numeral n)=PATerm.numeral n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg PATerm.succ ih

-- Standard proof of every new direct leaf by genuine existing Hilbert axioms.
def arithmeticInstances (x y:Nat):List DFormula:=
  let u:=PATerm.numeral x;let v:=PATerm.numeral y
  [.eq u u, .eq (.add u .zero) u, .eq (.mul u .zero) .zero,
   .neg (.eq (.succ u) .zero),
   .neg (.eq .zero (.succ u)),
   .imp (.eq (.succ u) (.succ v)) (.eq u v),
   .eq (.add u (.succ v)) (.succ (.add u v)),
   .eq (.mul u (.succ v)) (.add (.mul u v) u)]

theorem arithmeticInstances_proven (x y:Nat)(f:DFormula)(h:f∈arithmeticInstances x y):Nonempty (HilbertPA f):=by
  simp only [arithmeticInstances,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h
  · subst f;exact ⟨.refl _⟩
  · subst f
    have p:HilbertPA peanoAdd0:=.peano _ (by simp [PeanoAxioms])
    exact ⟨.mp (.all_elim _ _) p⟩
  · subst f
    have p:HilbertPA peanoMul0:=.peano _ (by simp [PeanoAxioms])
    exact ⟨.mp (.all_elim _ _) p⟩
  · subst f
    have p:HilbertPA peano0:=.peano _ (by simp [PeanoAxioms])
    exact ⟨.mp (.all_elim _ _) p⟩
  · subst f
    let t:=PATerm.succ (PATerm.numeral x)
    let h:DFormula:=.eq .zero t
    let g:DFormula:=.eq t .zero
    have hs : HilbertPA (.imp h (.imp (.eq .zero .zero) g)) :=
      .eq_sub (.eq (.var 0) .zero) .zero t
    have hp:HLocal [h] g:=.mp (.mp (.closed hs) (.hyp (by simp))) (.closed (.refl _))
    obtain ⟨hq⟩:=discharge hp
    obtain ⟨hr⟩:=local_empty hq
    obtain ⟨hc⟩:=hilbert_contra hr
    have pn:HilbertPA (.neg g):=.mp (.all_elim _ (PATerm.numeral x)) (.peano peano0 (by simp [PeanoAxioms]))
    exact ⟨.mp hc pn⟩
  · subst f
    have p:HilbertPA peanoInj:=.peano _ (by simp [PeanoAxioms])
    let body:DFormula:=.all (.imp (.eq (.succ (.var 1)) (.succ (.var 0))) (.eq (.var 1) (.var 0)))
    have q:HilbertPA (instAny body (PATerm.numeral x)):=.mp (.all_elim _ _) p
    have r:HilbertPA (.all (.imp (.eq (.succ (PATerm.numeral x)) (.succ (.var 0))) (.eq (PATerm.numeral x) (.var 0)))):=by
      simpa [body,instAny,substF,substT,under,instMap,numeral_lift] using q
    have z:=HilbertPA.mp (.all_elim _ (PATerm.numeral y)) r
    exact ⟨by simpa [instAny,substF,substT,instMap,numeral_subst] using z⟩
  · subst f
    have p:HilbertPA peanoAddS:=.peano _ (by simp [PeanoAxioms])
    let body:DFormula:=.all (.eq (.add (.var 1) (.succ (.var 0))) (.succ (.add (.var 1) (.var 0))))
    have q:HilbertPA (instAny body (PATerm.numeral x)):=.mp (.all_elim _ _) p
    have r:HilbertPA (.all (.eq (.add (PATerm.numeral x) (.succ (.var 0))) (.succ (.add (PATerm.numeral x) (.var 0)))) ) :=by
      simpa [body,instAny,substF,substT,under,instMap,numeral_lift] using q
    have z:=HilbertPA.mp (.all_elim _ (PATerm.numeral y)) r
    exact ⟨by simpa [instAny,substF,substT,instMap,numeral_subst] using z⟩
  · subst f
    have p:HilbertPA peanoMulS:=.peano _ (by simp [PeanoAxioms])
    let body:DFormula:=.all (.eq (.mul (.var 1) (.succ (.var 0))) (.add (.mul (.var 1) (.var 0)) (.var 1)))
    have q:HilbertPA (instAny body (PATerm.numeral x)):=.mp (.all_elim _ _) p
    have r:HilbertPA (.all (.eq (.mul (PATerm.numeral x) (.succ (.var 0))) (.add (.mul (PATerm.numeral x) (.var 0)) (PATerm.numeral x)))):=by
      simpa [body,instAny,substF,substT,under,instMap,numeral_lift] using q
    have z:=HilbertPA.mp (.all_elim _ (PATerm.numeral y)) r
    exact ⟨by simpa [instAny,substF,substT,instMap,numeral_subst] using z⟩

theorem arithmeticCodes_standard (x y:Nat):
    arithCodesM StandardNat (gnumTerm (PATerm.numeral x)) (gnumTerm (PATerm.numeral y))=
      (arithmeticInstances x y).map gnumDF:=rfl

theorem arithLeaf_standard (c:Nat)(h:ArithLeafRel StandardNat StandardNat_PA c):
    ∃f:DFormula,gnumDF f=c∧Nonempty (HilbertPA f):=by
  obtain ⟨x,y,u,v,hx,hy,hc⟩:=h
  have hu: u=gnumTerm (PATerm.numeral x):=(numeralRel_standard x u).mp hx
  have hv: v=gnumTerm (PATerm.numeral y):=(numeralRel_standard y v).mp hy
  rw [hu,hv,arithmeticCodes_standard] at hc
  obtain ⟨f,hf,hfc⟩:=List.mem_map.mp hc
  exact ⟨f,hfc,arithmeticInstances_proven x y f hf⟩

#print axioms arithLeaf_model
#print axioms arithLeafSigma
#print axioms arithmeticInstances_proven
#print axioms arithLeaf_standard
end ATG.PAResearch.L2725
