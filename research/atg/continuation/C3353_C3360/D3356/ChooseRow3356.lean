import BlockLiteral3356
import RowLiteral3356
namespace ATG.PAResearch.D3356
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229
open ATG.TwoSorted PaperI.Native
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P

-- Actual choose offset: s*243+t with accumulated five trits t.
-- Virtual input a (0..3) is supplied by QueryKernel side/read logic.
noncomputable def chooseR3356(s a t:A.α):A.α:=
  A.add (A.mul (A.add (A.mul s (num M 4)) a) (num M 243)) t

include P in
theorem chooseBound3356(q s a t:A.α)(hs:ltP A s q)
    (ha:ltP A a (num M 4))(ht:ltP A t (num M 243)):
    ltP A (chooseR3356 A P s a t) (A.mul q (num M 972)):=by
  have h1:=rowAddrBound2965 A P A.zero (num M 4) q s a hs ha
  unfold rowAddr2965 at h1
  rw [zero_add A C,zero_add A C] at h1
  have h2:=rowAddrBound2965 A P A.zero (num M 243) (A.mul q (num M 4))
    (A.add (A.mul s (num M 4)) a) t h1 ht
  unfold rowAddr2965 at h2
  rw [zero_add A C,zero_add A C,mul_assoc A C,←numMul2981 A P] at h2
  exact h2

-- Literal pure formula, free [r,k,q,a]. The two ex bind source-state
-- s and 5-trit accumulator t. No hypothetical FP row oracle.
def chooseD3356:DFormula:=
  .ex (.ex
    (dand (radixD3356 (.var 3) (.var 1) (.var 0) 243)
      (dand (dlt (.var 1) (.var 4))
        (dand (dlt (.var 5) (coeffT3356 4))
          (.eq (.var 2) (.add (.mul (.add (.mul (.var 1) (coeffT3356 4)) (.var 5))
             (coeffT3356 243)) (.var 0)))))))

def chooseEnv3356(r k q a:A.α):A.Env:=
  Arithmetic.push r (Arithmetic.push k (Arithmetic.push q (fun _=>a)))

include P in
theorem chooseDExact3356(r k q a:A.α):
    feval E (chooseEnv3356 A r k q a) chooseD3356↔
    ∃s t,DivRel A k (num M 243) s t∧ltP A s q∧ltP A a (num M 4)∧r=chooseR3356 A P s a t:=by
  unfold chooseD3356
  change (∃s t,feval E (Arithmetic.push t (Arithmetic.push s (chooseEnv3356 A r k q a))) (dand _ _))↔_
  constructor
  · rintro ⟨s,t,h⟩
    simp only [Arithmetic.dand_eval,radixDExact3356 A P,Arithmetic.dlt_eval E H,coeffTExact3356 A P] at h
    obtain ⟨hd,hs,ha,hr⟩:=h
    refine ⟨s,t,hd,hs,ha,?_⟩
    change r=A.add (A.mul (A.add (A.mul s (teval E _ (coeffT3356 4))) a)
       (teval E _ (coeffT3356 243))) t at hr
    rw [coeffTExact3356 A P,coeffTExact3356 A P] at hr
    exact hr
  · rintro ⟨s,t,hd,hs,ha,hr⟩
    refine ⟨s,t,?_⟩
    simp only [Arithmetic.dand_eval,radixDExact3356 A P,Arithmetic.dlt_eval E H,coeffTExact3356 A P]
    refine ⟨hd,hs,ha,?_⟩
    change r=A.add (A.mul (A.add (A.mul s (teval E _ (coeffT3356 4))) a)
       (teval E _ (coeffT3356 243))) t
    rw [coeffTExact3356 A P,coeffTExact3356 A P]
    exact hr

include P in
theorem actualChooseRow3356(k q a:A.α)
    (hk:ltP A k (A.mul (num M 243) q))(ha:ltP A a (num M 4)):
    ∃r,feval E (chooseEnv3356 A r k q a) chooseD3356∧
      ltP A r (A.mul q (num M 972))∧
      ∀r',feval E (chooseEnv3356 A r' k q a) chooseD3356 → r' = r:=by
  obtain ⟨s,t,h,hu⟩:=radixTotal3356 A P k 243 (by decide)
  have hs:ltP A s q:=by
    by_contra hn
    have hle:=not_lt_le A C _ _ hn
    have hm:=mul_mono_left A C _ _ (num M 243) hle
    have hb:leP A (A.mul (num M 243) s) k:=(div_bound A C _ _ _ _ h).1
    exact (lt_not_le A C _ _ hk) (le_trans A C _ _ _ hm hb)
  let r:=chooseR3356 A P s a t
  refine ⟨r,(chooseDExact3356 A P r k q a).mpr ⟨s,t,h,hs,ha,rfl⟩,
    chooseBound3356 A P q s a t hs ha h.2,?_⟩
  intro r' hr'
  obtain ⟨s',t',hd',_,_,he⟩:=(chooseDExact3356 A P r' k q a).mp hr'
  obtain ⟨hs',ht'⟩:=hu s' t' hd'
  rw [he,hs',ht']

#print axioms chooseBound3356
#print axioms chooseDExact3356
#print axioms actualChooseRow3356
end ATG.PAResearch.D3356
