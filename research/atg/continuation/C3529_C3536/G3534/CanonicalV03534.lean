import AllBounded3526
import BoundedCollect3526
import TrueChange3526
import Closure3510

namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVBoundedInduction
open ATG.TwoSorted ATG.BinaryPVLiteralGrammar ATG.BinaryPVConcreteBridge ATG.StandardV0
open G3502 ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 4000000

-- Include one more slot for the actual desired comprehension bound.
def numMapC (k:Nat):Map (k+k+1):=fun i=>if h:i<k then .var ⟨i,by omega⟩ else z
def strMapC (k:Nat):Map (k+k+1):=fun i=>if h:i<k then .var ⟨k+i,by omega⟩ else z
def boundC (k:Nat):Term (k+k+1):=.var ⟨k+k,by omega⟩
def allC (k:Nat):Term (k+k+1):=listCarrier (List.ofFn fun i:Fin (k+k+1)=>Term.var i)

theorem boundC_dom {P:Structure}{M:Model}(B:Bridge P M)(H:OrderFacts M)(K:CarrierLaws B)
    (k:Nat)(x:Env P (k+k+1)):
    M.le (B.num (value P (boundC k) x)) (B.num (value P (allC k) x)):=by
  apply listCarrier_dom B H K
  exact List.mem_ofFn.mpr ⟨_,rfl⟩

theorem mapC_dom {P:Structure}{M:Model}(B:Bridge P M)(H:OrderFacts M)(K:CarrierLaws B)
    (k:Nat)(x:Env P (k+k+1))(i:Nat)(hz:B.num (value P z x)=M.zero):
    M.le (nEnv B x (numMapC k) i) (B.num (value P (allC k) x)) ∧
    M.le (M.length (sEnv B x (strMapC k) i)) (B.num (value P (allC k) x)):=by
  change M.le (B.num (value P (numMapC k i) x)) (B.num (value P (allC k) x))∧
    M.le (M.length (B.str (value P (strMapC k i) x))) (B.num (value P (allC k) x))
  rw [← B.len_str]
  unfold numMapC strMapC
  split
  · constructor <;> apply listCarrier_dom B H K <;>
      exact List.mem_ofFn.mpr ⟨_,rfl⟩
  · rw [hz]
    exact ⟨H.zero _,H.zero _⟩

def numMapJ (k:Nat):Map (k+k+1+1)
  | 0=>.var 0
  | i+1=>weaken (len (numMapC k i))
def strMapJ (k:Nat):Map (k+k+1+1):=fun i=>weaken (strMapC k i)

theorem numMapJ_exact {P:Structure}(H:SmallFacts P)(k:Nat)(x:Env P (k+k+1))
    (j:(lenModel P H).Num)(i:Nat):
    value P (numMapJ k i) (extend j.val x)=
      (ATG.TwoSorted.push j (nEnv (lenBridge P H) x (numMapC k)) i).val:=by
  cases i with
  | zero=>rfl
  | succ i=>
    change value P (weaken (len (numMapC k i))) (extend j.val x)=L P (value P (numMapC k i) x)
    rw [value_weaken,value_len]

theorem strMapJ_exact {P:Structure}(H:SmallFacts P)(k:Nat)(x:Env P (k+k+1))
    (j:(lenModel P H).Num):
    sEnv (lenBridge P H) (extend j.val x) (strMapJ k)=
      sEnv (lenBridge P H) x (strMapC k):=by
  funext i
  change value P (weaken (strMapC k i)) (extend j.val x)=value P (strMapC k i) x
  exact value_weaken P _ _ _

-- Full old literal comprehension in every UOpen canonical length model.
theorem canonical_comprehension {P:Structure}(HU:UOpen P)(H:SmallFacts P):
    V0.Comprehension (lenModel P H):=by
  intro p v s Bnd
  let M:=lenModel P H
  let B:=lenBridge P H
  let O:=UOpen_order HU H
  let K:=UOpen_carriers HU H
  obtain ⟨k,hk⟩:=ATG.TwoSorted.ChoiceHull.formula_has_scope p
  let x:Env P (k+k+1):=fun j=>if h:j.val<k then Classical.choose (B.num_onto (v j.val))
    else if j.val<k+k then s (j.val-k) else Classical.choose (B.num_onto Bnd)
  let v':NEnv M:=nEnv B x (numMapC k)
  let s':SEnv M:=sEnv B x (strMapC k)
  have hv:Agree k v v':=by
    intro i hi
    change v i=B.num (value P (numMapC k i) x)
    unfold numMapC
    rw [dif_pos hi]
    change v i=B.num (x ⟨i,by omega⟩)
    simp only [x,dif_pos hi]
    exact (Classical.choose_spec (B.num_onto (v i))).symm
  have hs:Agree k s s':=by
    intro i hi
    change s i=value P (strMapC k i) x
    unfold strMapC
    rw [dif_pos hi]
    change s i=x ⟨k+i,by omega⟩
    simp [x,show ¬k+i<k from by omega,show k+i<k+k from by omega,show k+i-k=i from by omega]
  have hBnum:B.num (value P (boundC k) x)=Bnd:=by
    change B.num (x ⟨k+k,by omega⟩)=Bnd
    simp only [x,show ¬k+k<k from by omega,dif_neg,lt_irrefl,if_false]
    exact Classical.choose_spec (B.num_onto Bnd)
  have hB:value P (len (boundC k)) x=Bnd.val:=by
    rw [value_len]
    exact congrArg Subtype.val hBnum
  have hdom:M.le Bnd (B.num (value P (allC k) x)):=by
    rw [←hBnum];exact boundC_dom B O K k x
  have hall (i:Nat):M.le (v' i) (B.num (value P (allC k) x))∧
      M.le (M.length (s' i)) (B.num (value P (allC k) x)):=
    mapC_dom B O K k x i (canonical_map_zero HU H x)
  obtain ⟨Z,hZ,hbits⟩:=mapped_bounded_collect HU H p (numMapJ k) (strMapJ k)
    (boundC k) (allC k) x v' s' Bnd hB
    (fun j _ i=>numMapJ_exact H k x j i)
    (fun j _=>strMapJ_exact H k x j)
    (fun j hj i=>by
      cases i with
      | zero=>exact O.trans _ _ _ hj hdom
      | succ i=>exact (hall i).1)
    (fun i=>(hall i).2)
  refine ⟨Z,hZ,?_⟩
  intro j hj
  have hvj:Agree k (ATG.TwoSorted.push j v) (ATG.TwoSorted.push j v'):=by
    intro i hi
    cases i with
    | zero=>rfl
    | succ i=>exact hv i (by omega)
  exact (hbits j hj).trans (formula_local p hk hvj hs).symm

theorem canonical_V0 {P:Structure}(HU:UOpen P)(H:SmallFacts P):
    ATG.TwoSorted.FullFormula.Satisfies (lenModel P H) V0.Axiom:=
  V0.satisfies_base _ (canonical_basic HU H) (canonical_comprehension HU H)

theorem true_open_V0 {P:Structure}(HU:UOpen P):
    ATG.TwoSorted.FullFormula.Satisfies (lenModel P (UOpen_smallFacts HU)) V0.Axiom:=
  canonical_V0 HU (UOpen_smallFacts HU)

-- Complete exact runtime-base equivalence under ONLY the true-open schema,
-- with the same historical decision machine, Val and terminal traces.
theorem true_open_binary_offset_equiv {P:Structure}(HU:UOpen P):
    Holds P Fin.elim0 BinaryOffset3↔Holds P Fin.elim0 BinaryTDec:=
  binary_true_offset_equiv HU (UOpen_smallFacts HU) (true_open_V0 HU)

#print axioms boundC_dom
#print axioms mapC_dom
#print axioms numMapJ_exact
#print axioms strMapJ_exact
#print axioms canonical_comprehension
#print axioms canonical_V0
#print axioms true_open_V0
#print axioms true_open_binary_offset_equiv
end
end G3510
