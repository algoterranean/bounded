import HorizonProjection3582
namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVProof
open ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 4000000

def horizon5_3582:Term 5:=substTerm baseMap3574 horizonTerm3582
def emit5_3582 (dec:PaidTraceRep3582):Term 5:=substTerm ![.var 4,.var 2,horizon5_3582] dec.emit
def recoveryLaw3582 (dec:PaidTraceRep3582):OpenFormula 5:=
  .imp canonAtom3574
    (.and (.eq (emit5_3582 dec) (.var 1))
      (.and (.eq (oneCarrier3582 horizon5_3582) horizon5_3582)
        (.imp (.eq (.var 2) z) (.eq horizon5_3582 z))))

theorem horizon5_standard3582 (x:Args 5):
    evalTerm horizon5_3582 x=horizon3574 (x 4) (x 3) (x 2) (x 1) (x 0):=by
  rw [horizon5_3582,eval_subst_std]
  have he:(fun j=>evalTerm (baseMap3574 j) x)=sixEnv (x 4) (x 3) (x 2) (0:Nat) (x 1) (x 0):=by
    funext j;fin_cases j <;> rfl
  rw [he];rfl

theorem emit5_standard3582 (dec:PaidTraceRep3582)(x:Args 5):
    evalTerm (emit5_3582 dec) x=evalTerm dec.emit ![x 4,x 2,horizon3574 (x 4) (x 3) (x 2) (x 1) (x 0)]:=by
  rw [emit5_3582,eval_subst_std]
  congr 1
  funext j;fin_cases j <;> first | rfl | exact horizon5_standard3582 x

theorem recovery_standard3582 (dec:PaidTraceRep3582)(x:Args 5):
    standardEval x (recoveryLaw3582 dec):=by
  change standardEval x canonAtom3574→
    evalTerm (emit5_3582 dec) x=x 1∧
    evalTerm (oneCarrier3582 horizon5_3582) x=evalTerm horizon5_3582 x∧
      (x 2=(0:Nat)→evalTerm horizon5_3582 x=0)
  intro h
  have hc:= (std_canon3574 _ _ _ _ _).mp
    ((canon_atom_exact3574 standardStructure x).mp ((standard_open _ _).mpr h))
  rw [emit5_standard3582,oneCarrier_exact3582,horizon5_standard3582]
  refine ⟨paid_recover_standard3582 dec _ _ _ _ _ hc,?_,paid_horizon_empty3582 _ _ _ _ _ hc⟩
  rw [horizon_eq3582,lengthCarrier_size]

def HorizonM3582 (P:Structure)(E D F Z a:P.Carrier):P.Carrier:=
  value P horizon5_3582 (fiveEnv3574 E D F Z a)
def EmitM3582 (P:Structure)(dec:PaidTraceRep3582)(E F T:P.Carrier):P.Carrier:=
  value P dec.emit ![E,F,T]
def CanonTimeM3582 (P:Structure)(F T:P.Carrier):Prop:=
  value P (oneCarrier3582 (.var 0:Term 1)) (fun _=>T)=T∧
  (F=zeroWord3574 P→T=zeroWord3574 P)

theorem horizon_normal_value3582 (P:Structure){n:Nat}(t:Term n)(x:Env P n):
    value P (oneCarrier3582 t) x=
      value P (oneCarrier3582 (.var 0:Term 1)) (fun _=>value P t x):=by
  have ho : ∀{k:Nat}(y:Env P k),value P (one:Term k) y=P.func (.succ:Code 1) (fun _=>zeroWord3574 P):=by
    intro k y
    change P.func (.succ:Code 1) _=_
    congr 1
    funext j
    exact value_zeroWord3574 P y
  let y:Env P 1:=fun _=>value P t x
  change value P (ms (sh t one) one) x=value P (ms (sh (.var 0) one) one) y
  change P.func (.msp:Code 2) _=P.func (.msp:Code 2) _
  congr 1
  funext j;fin_cases j
  · change P.func (.smash:Code 2) _=P.func (.smash:Code 2) _
    congr 1
    funext k;fin_cases k
    · rfl
    · exact (ho x).trans (ho y).symm
  · exact (ho x).trans (ho y).symm

theorem recovery_model3582 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582)(E D F Z a:P.Carrier)
    (h:CanonM3574 P E D F Z a):
    let T:=HorizonM3582 P E D F Z a
    EmitM3582 P dec E F T=Z∧CanonTimeM3582 P F T:=by
  let x:=fiveEnv3574 E D F Z a
  have hh:=HU _ (recovery_standard3582 dec) x
  change Holds P x (embedOpen canonAtom3574)→
    value P (emit5_3582 dec) x=x 1∧
    value P (oneCarrier3582 horizon5_3582) x=value P horizon5_3582 x∧
      (x 2=value P z x→value P horizon5_3582 x=value P z x) at hh
  have hc:Holds P x (embedOpen canonAtom3574):=(canon_atom_exact3574 P x).mpr h
  obtain ⟨hE,hT,hz⟩:=hh hc
  rw [horizon_normal_value3582] at hT
  rw [value_zeroWord3574] at hz
  have he:value P (emit5_3582 dec) x=EmitM3582 P dec E F (HorizonM3582 P E D F Z a):=by
    unfold emit5_3582 EmitM3582
    rw [value_subst]
    congr 1
    funext j;fin_cases j <;> rfl
  rw [he] at hE
  exact ⟨hE,hT,hz⟩

-- The actual old canonical-deferred context is [w,a,Z,F,D,E].
-- Replace the physically paid Z with its canonical unary-length T, and
-- reconstruct the entire actual old record inside the formed matrix.
def paidEmit6_3582 (dec:PaidTraceRep3582):Term 6:=substTerm ![.var 5,.var 3,.var 2] dec.emit
def paidExpandMap3582 (dec:PaidTraceRep3582):Sub 6 6:=![.var 0,.var 1,paidEmit6_3582 dec,.var 3,.var 4,.var 5]
def paidDeferredAtom3582 (dec:PaidTraceRep3582):OpenFormula 6:=
  .and (openSub (paidExpandMap3582 dec) canonicalDeferredAtom3574)
    (.and (.eq (oneCarrier3582 (.var 2)) (.var 2))
      (.imp (.eq (.var 3) z) (.eq (.var 2) z)))

def PaidDeferredD3582 (dec:PaidTraceRep3582):Form 0:=
  .some (.some (.all (.some (.some (.all (embedOpen (paidDeferredAtom3582 dec)))))))

theorem paid_atom_exact3582 (P:Structure)(dec:PaidTraceRep3582)(E D F T a w:P.Carrier):
    Holds P (deferredEnv3574 E D F T a w) (embedOpen (paidDeferredAtom3582 dec))↔
    Holds P (deferredEnv3574 E D F (EmitM3582 P dec E F T) a w) (embedOpen canonicalDeferredAtom3574)∧
      CanonTimeM3582 P F T:=by
  let x:=deferredEnv3574 E D F T a w
  have he:value P (paidEmit6_3582 dec) x=EmitM3582 P dec E F T:=by
    unfold paidEmit6_3582 EmitM3582
    rw [value_subst]
    congr 1
    funext j;fin_cases j <;> rfl
  have hm:envSub P x (paidExpandMap3582 dec)=deferredEnv3574 E D F (EmitM3582 P dec E F T) a w:=by
    funext j;fin_cases j <;> first | rfl | exact he
  change (Holds P x (embedOpen (openSub (paidExpandMap3582 dec) canonicalDeferredAtom3574))∧
    (value P (oneCarrier3582 (.var 2)) x=T)∧(F=value P z x→T=value P z x))↔_
  rw [openSub_exact,hm,horizon_normal_value3582,value_zeroWord3574]
  rfl

theorem paid_deferred_equiv3582 {P:Structure}(HU:UOpen P)(dec:PaidTraceRep3582):
    Holds P Fin.elim0 (PaidDeferredD3582 dec)↔Holds P Fin.elim0 BinaryTDec:=by
  rw [←canonicalDeferred_equiv3574 HU]
  change (∃E D:P.Carrier,∀F:P.Carrier,∃T a:P.Carrier,∀w:P.Carrier,
    Holds P (deferredEnv3574 E D F T a w) (embedOpen (paidDeferredAtom3582 dec)))↔_
  change _↔(∃E D:P.Carrier,∀F:P.Carrier,∃Z a:P.Carrier,∀w:P.Carrier,
    Holds P (deferredEnv3574 E D F Z a w) (embedOpen canonicalDeferredAtom3574))
  simp only [paid_atom_exact3582]
  constructor
  · rintro ⟨E,D,h⟩
    exact ⟨E,D,fun F=>by obtain ⟨T,a,hr⟩:=h F;exact ⟨_,a,fun w=>(hr w).1⟩⟩
  · rintro ⟨E,D,h⟩
    refine ⟨E,D,?_⟩
    intro F
    obtain ⟨Z,a,hr⟩:=h F
    have hc:=((deferred_atom_exact3574 P E D F Z a (zeroWord3574 P)).mp (hr (zeroWord3574 P))).1
    obtain ⟨he,ht⟩:=recovery_model3582 HU dec E D F Z a hc
    refine ⟨HorizonM3582 P E D F Z a,a,fun w=>⟨?_,ht⟩⟩
    rw [he];exact hr w

#print axioms recovery_standard3582
#print axioms recovery_model3582
#print axioms paid_atom_exact3582
#print axioms paid_deferred_equiv3582
end
end G3510
