import OpenTester3510
import PaperIIBinarySourceSharpSlim2418
namespace G3510
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBoundedInduction ATG.BinaryPVBaseAxioms ATG.BinaryPVProof
open ATG.BinaryPVSharpSearch1071
open ATG.PaperII.BinarySourceSharpSlim2418 (selTerm selTerm_spec)
set_option maxHeartbeats 3000000
noncomputable section

def TestTruth (M:Structure){n:Nat}(x:Env M n)(p:Sharp n):Prop:=
  Holds M x (embedOpen (OTest p))

theorem standard_model_test {n:Nat}(x:Args n)(p:Sharp n):
    TestTruth standardStructure x p↔Holds standardStructure x (bEmbed (sharpB p)):=
  (standard_open (OTest p) x).trans (test_standard p x)

def SomeForward {n:Nat}(p:Sharp (n+1))(t:Term n):OpenFormula (n+1):=
  .imp (.and (.le (.var 0) (weaken (len t))) (OTest p)) (TestShift (.someLen t p))

def SomeBackward {n:Nat}(p:Sharp (n+1))(t:Term n):OpenFormula n:=
  .imp (OTest (.someLen t p)) (.and (.le (selTerm p t) (len t)) (TestAt p (selTerm p t)))

def AllForward {n:Nat}(p:Sharp (n+1))(t:Term n):OpenFormula (n+1):=
  .imp (.and (TestShift (.allLen t p)) (.le (.var 0) (weaken (len t)))) (OTest p)

def AllBackward {n:Nat}(p:Sharp (n+1))(t:Term n):OpenFormula n:=
  .imp (.not (OTest (.allLen t p))) (.and (.le (selTerm (.not p) t) (len t))
    (.not (TestAt p (selTerm (.not p) t))))

theorem some_forward_standard {n:Nat}(p:Sharp (n+1))(t:Term n)(X:Args (n+1)):
    standardEval X (SomeForward p t):=by
  let x:Args n:=fun j=>X j.succ
  let y:=X 0
  have he:extend y x=X:=by funext j;cases j using Fin.cases <;>rfl
  rw [←he,←standard_open]
  change ((standardStructure.le y (value standardStructure (weaken (len t)) (extend y x)))∧TestTruth standardStructure (extend y x) p)→_
  rintro ⟨hB,hP⟩
  rw [value_weaken] at hB
  apply (test_shift_model standardStructure (.someLen t p) x y).mpr
  apply (standard_model_test x (.someLen t p)).mpr
  exact (some_sem standardStructure x (len t) (sharpB p)).mpr
    ⟨y,hB,(standard_model_test (extend y x) p).mp hP⟩

theorem some_backward_standard {n:Nat}(p:Sharp (n+1))(t:Term n)(x:Args n):
    standardEval x (SomeBackward p t):=by
  rw [←standard_open]
  change TestTruth standardStructure x (.someLen t p)→
    standardStructure.le (value standardStructure (selTerm p t) x) (value standardStructure (len t) x)∧_
  intro h
  obtain ⟨j,hj,hp⟩:=(some_sem standardStructure x (len t) (sharpB p)).mp ((standard_model_test x (.someLen t p)).mp h)
  rw [standard_value] at hj
  obtain ⟨ha,hv⟩:=selTerm_spec p t x ⟨j,hj,hp⟩
  refine ⟨?_,(test_at_model standardStructure p (selTerm p t) x).mpr ?_⟩
  · rw [standard_value,standard_value];exact ha
  · apply (standard_model_test _ p).mpr
    rw [standard_value];exact hv

theorem all_forward_standard {n:Nat}(p:Sharp (n+1))(t:Term n)(X:Args (n+1)):
    standardEval X (AllForward p t):=by
  let x:Args n:=fun j=>X j.succ
  let y:=X 0
  have he:extend y x=X:=by funext j;cases j using Fin.cases <;>rfl
  rw [←he,←standard_open]
  rintro ⟨h,hB⟩
  change standardStructure.le y (value standardStructure (weaken (len t)) (extend y x)) at hB
  rw [value_weaken] at hB
  apply (standard_model_test _ p).mpr
  exact (all_sem standardStructure x (len t) (sharpB p)).mp
    ((standard_model_test x (.allLen t p)).mp ((test_shift_model standardStructure (.allLen t p) x y).mp h)) y hB

theorem all_backward_standard {n:Nat}(p:Sharp (n+1))(t:Term n)(x:Args n):
    standardEval x (AllBackward p t):=by
  classical
  rw [←standard_open]
  change ¬TestTruth standardStructure x (.allLen t p)→
    standardStructure.le (value standardStructure (selTerm (.not p) t) x) (value standardStructure (len t) x)∧_
  intro h
  have hall:¬∀j,standardStructure.le j (value standardStructure (len t) x)→
      Holds standardStructure (extend j x) (bEmbed (sharpB p)):=by
    intro g;exact h ((standard_model_test x (.allLen t p)).mpr ((all_sem standardStructure x (len t) (sharpB p)).mpr g))
  push_neg at hall
  obtain ⟨j,hj,hn⟩:=hall
  rw [standard_value] at hj
  obtain ⟨ha,hv⟩:=selTerm_spec (.not p) t x ⟨j,hj,hn⟩
  refine ⟨?_,?_⟩
  · rw [standard_value,standard_value];exact ha
  · intro H
    have hh:=(standard_model_test _ p).mp ((test_at_model standardStructure p (selTerm (.not p) t) x).mp H)
    rw [standard_value] at hh
    exact hv hh

-- These are two generic arbitrary-model quantifier elimination steps.
theorem model_some_test {M:Structure}(HU:UOpen M){n:Nat}(p:Sharp (n+1))(t:Term n)(x:Env M n):
    TestTruth M x (.someLen t p)↔∃y:M.Carrier,M.le y (value M (len t) x)∧TestTruth M (extend y x) p:=by
  constructor
  · intro h
    have hb:=HU (SomeBackward p t) (some_backward_standard p t) x h
    exact ⟨value M (selTerm p t) x,hb.1,(test_at_model M p (selTerm p t) x).mp hb.2⟩
  · rintro ⟨y,hB,hP⟩
    apply (test_shift_model M (.someLen t p) x y).mp
    have hU:=HU (SomeForward p t) (some_forward_standard p t) (extend y x)
    apply hU
    exact ⟨by change M.le y (value M (weaken (len t)) (extend y x));rw [value_weaken];exact hB,hP⟩

theorem model_all_test {M:Structure}(HU:UOpen M){n:Nat}(p:Sharp (n+1))(t:Term n)(x:Env M n):
    TestTruth M x (.allLen t p)↔∀y:M.Carrier,M.le y (value M (len t) x)→TestTruth M (extend y x) p:=by
  constructor
  · intro h y hB
    have hU:=HU (AllForward p t) (all_forward_standard p t) (extend y x)
    apply hU
    exact ⟨(test_shift_model M (.allLen t p) x y).mpr h,by change M.le y (value M (weaken (len t)) (extend y x));rw [value_weaken];exact hB⟩
  · intro h
    classical
    by_contra hn
    have hU:=HU (AllBackward p t) (all_backward_standard p t) x hn
    exact hU.2 ((test_at_model M p (selTerm (.not p) t) x).mpr (h _ hU.1))

theorem sharp_test_model {M:Structure}(HU:UOpen M) : ∀{n:Nat}(p:Sharp n)(x:Env M n),
    TestTruth M x p↔Holds M x (bEmbed (sharpB p)):=by
  intro n p
  induction p with
  | openF p=>exact open_test_atomic HU p
  | not p hp=>intro x;exact (open_test_not HU p x).trans (not_congr (hp x))
  | and p q hp hq=>intro x;exact (open_test_and HU p q x).trans (and_congr (hp x) (hq x))
  | or p q hp hq=>intro x;exact (open_test_or HU p q x).trans (or_congr (hp x) (hq x))
  | imp p q hp hq=>intro x;exact (open_test_imp HU p q x).trans (imp_congr (hp x) (hq x))
  | someLen t p hp=>
    intro x
    rw [model_some_test HU,sharpB,some_sem]
    exact exists_congr (fun y=>and_congr_right (fun _=>hp _))
  | allLen t p hp=>
    intro x
    rw [model_all_test HU,sharpB,all_sem]
    exact forall_congr' (fun y=>imp_congr_right (fun _=>hp _))

#print axioms standard_model_test
#print axioms some_forward_standard
#print axioms some_backward_standard
#print axioms all_forward_standard
#print axioms all_backward_standard
#print axioms model_some_test
#print axioms model_all_test
#print axioms sharp_test_model
end
end G3510
