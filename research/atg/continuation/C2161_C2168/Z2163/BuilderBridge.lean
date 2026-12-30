import Product
import Builder
namespace Z2163
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138 D2146 D2154 Z2155Builder
noncomputable section
set_option maxHeartbeats 6000000

theorem gateValue_bool {n:Nat} (pw plan j r:Term n):Derives [] (boolForm (gateValue pw plan j r)) := by
 unfold gateValue
 apply choose_bool_obj
 · exact eq_boolean_at _ _
 · exact Derives.orR (Derives.eqRefl _)
 · apply choose_bool_obj
   · exact eq_boolean_at _ _
   · exact bool_mul_obj _ _ (bit_boolean _) (bit_boolean _)
   · apply choose_bool_obj
     · exact eq_boolean_at _ _
     · exact bit_boolean _
     · exact Derives.orL (Derives.eqRefl _)

def builderStepR {n:Nat} (r p nc pw plan:Term n):Term n :=
 addT r (mulT (gateValue pw plan (lenT p) r) (weight nc p))

theorem builderStep_eq {n:Nat} {Γ:List (Form n)} (r p nc pw plan:Term n) (e:Bool)
    (h:Derives Γ (.eq (gateValue pw plan (lenT p) r) (cv e))) :
    Derives Γ (.eq (builderStepR r p nc pw plan) (appendWeight nc p r e)) :=
 binary_congr_right .add r _ _ (binary_congr_left .mul _ _ _ h)

def builderFitHead {n:Nat} (r p cur nc:Term n):Form n :=
 .and (.eq (mspT r (pos nc p)) C0) (.and (.not (.eq cur C0)) (.eq (mspT cur C1) p))

theorem builder_step_fit {n:Nat} (r p cur nc pw plan:Term n):
 Derives [] (.imp (builderFitHead r p cur nc)
  (.and (.le (builderStepR r p nc pw plan) (weight nc cur))
        (.eq (mspT (builderStepR r p nc pw plan) (pos nc cur)) C0))) := by
 apply Derives.impI
 let H:=builderFitHead r p cur nc
 have h:Derives [H] H:=Derives.hyp (by simp)
 have helper (e:Bool) (he:Derives (.eq (gateValue pw plan (lenT p) r) (cv e)::[H])
     (.eq (gateValue pw plan (lenT p) r) (cv e))):
     Derives (.eq (gateValue pw plan (lenT p) r) (cv e)::[H])
       (.and (.le (builderStepR r p nc pw plan) (weight nc cur))
        (.eq (mspT (builderStepR r p nc pw plan) (pos nc cur)) C0)) := by
   have hEq:=builderStep_eq r p nc pw plan e he
   have hc:=Derives.impE (weak0 (actual_step_cap nc p cur r e)) (wcons (.eq (gateValue pw plan (lenT p) r) (cv e)) h)
   have hf:=Derives.impE (weak0 (actual_step_fit nc p cur r e)) (wcons (.eq (gateValue pw plan (lenT p) r) (cv e)) h)
   exact Derives.andI (replace_le_left (eq_symm_object hEq) hc)
     (eq_trans_obj (binary_congr_left .msp _ _ _ hEq) hf)
 apply Derives.orE (weak0 (gateValue_bool pw plan (lenT p) r))
 · exact helper false (Derives.hyp (by simp))
 · exact helper true (Derives.hyp (by simp))

theorem builder_step_old_bit {n:Nat} (r p nc pw plan i:Term n):
 Derives [] (.imp (strictF i (pos nc p))
  (.eq (bitT (builderStepR r p nc pw plan) i) (bitT r i))) := by
 apply Derives.impI
 let H:=strictF i (pos nc p)
 have h:Derives [H] H:=Derives.hyp (by simp)
 apply Derives.orE (weak0 (gateValue_bool pw plan (lenT p) r))
 · have he:Derives (.eq (gateValue pw plan (lenT p) r) C0::[H]) (.eq (gateValue pw plan (lenT p) r) C0):=Derives.hyp (by simp)
   have hEq:=eq_trans_obj (builderStep_eq r p nc pw plan false he) (weak0 (weighted_append_zero nc p r))
   exact unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i hEq)
 · have he:Derives (.eq (gateValue pw plan (lenT p) r) C1::[H]) (.eq (gateValue pw plan (lenT p) r) C1):=Derives.hyp (by simp)
   have hEq:=eq_trans_obj (builderStep_eq r p nc pw plan true he) (weak0 (weighted_append_one nc p r))
   exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i hEq))
      (Derives.impE (weak0 (weighted_append nc p r i)) (wcons (.eq (gateValue pw plan (lenT p) r) C1) h))

theorem builder_step_new_bit {n:Nat} (r p nc pw plan:Term n):
 Derives [] (.imp (.eq (mspT r (pos nc p)) C0)
  (.eq (bitT (builderStepR r p nc pw plan) (pos nc p)) (gateValue pw plan (lenT p) r))) := by
 apply Derives.impI
 let H:Form n:=.eq (mspT r (pos nc p)) C0
 have h:Derives [H] H:=Derives.hyp (by simp)
 apply Derives.orE (weak0 (gateValue_bool pw plan (lenT p) r))
 · have he:Derives (.eq (gateValue pw plan (lenT p) r) C0::[H]) (.eq (gateValue pw plan (lenT p) r) C0):=Derives.hyp (by simp)
   have hEq:=eq_trans_obj (builderStep_eq r p nc pw plan false he) (weak0 (weighted_append_zero nc p r))
   have hzero:=eq_trans_obj (unary_congr_obj bit0Code _ _ (wcons (.eq (gateValue pw plan (lenT p) r) C0) h)) (weak0 bit_zero_ground_at)
   exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ _ hEq)) (eq_trans_obj hzero (eq_symm_object he))
 · have he:Derives (.eq (gateValue pw plan (lenT p) r) C1::[H]) (.eq (gateValue pw plan (lenT p) r) C1):=Derives.hyp (by simp)
   have hEq:=eq_trans_obj (builderStep_eq r p nc pw plan true he) (weak0 (weighted_append_one nc p r))
   exact eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ _ hEq))
      (eq_trans_obj (Derives.impE (weak0 (weighted_top nc p r)) (wcons (.eq (gateValue pw plan (lenT p) r) C1) h)) (eq_symm_object he))

theorem actual_builder_term_exact : extendStepTerm=builderStepR (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) := rfl

theorem archived_builder_step_fit (r p cur nc pw plan:Term 6):
 Archived.PrintedProvable (Archived.closeAll (.imp (builderFitHead r p cur nc)
  (.and (.le (builderStepR r p nc pw plan) (weight nc cur))
        (.eq (mspT (builderStepR r p nc pw plan) (pos nc cur)) C0)))) :=
 exact_archived_transfer _ (builder_step_fit r p cur nc pw plan)
theorem archived_builder_step_old (r p nc pw plan i:Term 6):
 Archived.PrintedProvable (Archived.closeAll (.imp (strictF i (pos nc p))
  (.eq (bitT (builderStepR r p nc pw plan) i) (bitT r i)))) :=
 exact_archived_transfer _ (builder_step_old_bit r p nc pw plan i)
theorem archived_builder_step_new (r p nc pw plan:Term 5):
 Archived.PrintedProvable (Archived.closeAll (.imp (.eq (mspT r (pos nc p)) C0)
  (.eq (bitT (builderStepR r p nc pw plan) (pos nc p)) (gateValue pw plan (lenT p) r)))) :=
 exact_archived_transfer _ (builder_step_new_bit r p nc pw plan)

#print axioms gateValue_bool
#print axioms builderStep_eq
#print axioms builder_step_fit
#print axioms builder_step_old_bit
#print axioms builder_step_new_bit
#print axioms actual_builder_term_exact
#print axioms archived_builder_step_fit
#print axioms archived_builder_step_old
#print axioms archived_builder_step_new
end
end Z2163
