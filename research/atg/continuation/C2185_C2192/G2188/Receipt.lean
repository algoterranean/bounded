import G2188SafeBase
namespace G2188Receipt
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2154 R2169 R2177
open G2188Maps ROOT2167 ROOT2175
noncomputable section
set_option maxHeartbeats 6000000

-- The genuine marked word has high marker, hence |F|=rawBits+1.
-- Raw even is exactly odd represented marked length.
def gateT {n:Nat}(all:Bool)(F:Term n):Term n :=
 if all then C1 else bitT (lenT F) C0
def receiptBody {n:Nat}(all:Bool)(k legal:Code 1)(F Y:Term n):Term n :=
 mulT (gateT all F) (mulT (testT legal F) (eqT (unary k F) Y))
def receiptCode (all:Bool)(k legal:Code 1):Code 2 :=
 .compose (receiptBody all k legal (.var 0) (.var 1))
def receiptT {n:Nat}(all:Bool)(k legal:Code 1)(F Y:Term n):Term n:=binary (receiptCode all k legal) F Y

theorem gate_boolean {n:Nat}(all:Bool)(F:Term n):Derives [] (boolForm (gateT all F)) := by
 cases all
 · exact bit_boolean (mspT (lenT F) C0)
 · exact Derives.orR (Derives.eqRefl C1)
theorem receipt_expand {n:Nat}(all:Bool)(k legal:Code 1)(F Y:Term n):
 Derives [] (.eq (receiptT all k legal F Y) (receiptBody all k legal F Y)) := by
 let body:Term 2:=receiptBody all k legal (.var 0) (.var 1)
 let s:Sub 2 n:=Fin.cases F (fun _=>Y)
 have ht:=Derives.sub s (Derives.ax (Ax.term body):Derives [] (embedOpen (termAxiom body)))
 have he:substTerm s body=receiptBody all k legal F Y:=by
   unfold body receiptBody testT eqT lessT gateT bitT lenT mspT mulT
   cases all <;> simp only[Bool.false_eq_true,if_false,if_true,subst_binary,subst_unary,subst_const_zero,subst_const_one,substTerm,s] <;> rfl
 simpa only[List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,receiptT,receiptCode,binary,body,s] using ht
theorem receipt_body_boolean {n:Nat}(all:Bool)(k legal:Code 1)(F Y:Term n):
 Derives [] (boolForm (receiptBody all k legal F Y)) :=
 bool_mul_obj _ _ (gate_boolean all F)
  (bool_mul_obj _ _ (test_boolean legal F) (eq_boolean_at (unary k F) Y))
theorem receipt_rel_exact {n:Nat}(all:Bool)(k legal:Code 1)(F Y:Term n):
 Derives [] (.eq (relT (receiptCode all k legal) F Y) (receiptBody all k legal F Y)) := by
 unfold relT
 exact eq_trans_obj (binary_congr_right lessCode C0 _ _ (receipt_expand all k legal F Y))
  (positive_bit _ (receipt_body_boolean all k legal F Y))
def receiptPassF {n:Nat}(all:Bool)(k legal:Code 1)(F Y:Term n):Form n :=
 .and (.eq (gateT all F) C1) (.and (.eq (testT legal F) C1) (.eq (unary k F) Y))
theorem receipt_iff {n:Nat}(all:Bool)(k legal:Code 1)(F Y:Term n):
 Derives [] (.and
   (.imp (.eq (relT (receiptCode all k legal) F Y) C1) (receiptPassF all k legal F Y))
   (.imp (receiptPassF all k legal F Y) (.eq (relT (receiptCode all k legal) F Y) C1))) := by
 apply Derives.andI
 · apply Derives.impI
   let X:Form n:=.eq (relT (receiptCode all k legal) F Y) C1
   have h:Derives [X] X:=Derives.hyp (by simp)
   have hm:=eq_trans_obj (eq_symm_object (weak0 (receipt_rel_exact all k legal F Y))) h
   have hp:=boolProduct_one (gateT all F) (mulT (testT legal F) (eqT (unary k F) Y))
     (weak0 (gate_boolean all F))
     (weak0 (bool_mul_obj _ _ (test_boolean legal F) (eq_boolean_at (unary k F) Y))) hm
   have hq:=boolProduct_one (testT legal F) (eqT (unary k F) Y) (weak0 (test_boolean legal F)) (weak0 (eq_boolean_at (unary k F) Y)) (Derives.andR hp)
   exact Derives.andI (Derives.andL hp) (Derives.andI (Derives.andL hq)
     (Derives.impE (Derives.andL (weak0 (eqCorrect_source (unary k F) Y))) (Derives.andR hq)))
 · apply Derives.impI
   let X:=receiptPassF all k legal F Y
   have h:Derives [X] X:=Derives.hyp (by simp)
   have he:=Derives.impE (Derives.andR (weak0 (eqCorrect_source (unary k F) Y))) (Derives.andR (Derives.andR h))
   have hm:=mul_one_intro _ _ (Derives.andL (Derives.andR h)) he
   exact eq_trans_obj (weak0 (receipt_rel_exact all k legal F Y)) (mul_one_intro _ _ (Derives.andL h) hm)

def selectedCode (all:Bool)(k legal:Code 1):Code 1:=safeCode (fixedCode k) k (receiptCode all k legal)
def selectedT {n:Nat}(all:Bool)(k legal:Code 1)(F:Term n):Term n:=unary (selectedCode all k legal) F
theorem gate_reject_keeps {n:Nat}(all:Bool)(k legal:Code 1)(F:Term n):
 Derives [] (.imp (.eq (gateT all F) C0) (.eq (selectedT all k legal F) F)) := by
 apply Derives.impI
 let X:Form n:=.eq (gateT all F) C0
 have h:Derives [X] X:=Derives.hyp (by simp)
 apply Derives.orE (weak0 (em_obj (.eq (selectedT all k legal F) F)))
 · exact Derives.hyp (by simp)
 · let Y:Form n:=.not (.eq (selectedT all k legal F) F)
   have hn:Derives [Y,X] Y:=Derives.hyp (by simp)
   have hc:=Derives.impE (weak0 (changed_certified k (receiptCode all k legal) F)) hn
   have hr:=Derives.impE (Derives.andL (weak0 (receipt_iff all k legal F (unary k F)))) (Derives.andR (Derives.andR hc))
   exact Derives.falseE (zero_one_false (eq_trans_obj (eq_symm_object (wcons _ h)) (Derives.andL hr)))
theorem accepted_candidate {n:Nat}(all:Bool)(k legal:Code 1)(F:Term n):
 Derives [] (.imp (.and (.eq (unary k (unary k F)) (unary k F))
    (.and (.eq (gateT all F) C1) (.eq (testT legal F) C1)))
   (.eq (selectedT all k legal F) (unary k F))) := by
 apply Derives.impI
 let X:Form n:=.and (.eq (unary k (unary k F)) (unary k F)) (.and (.eq (gateT all F) C1) (.eq (testT legal F) C1))
 have h:Derives [X] X:=Derives.hyp (by simp)
 have hpass:Derives [X] (receiptPassF all k legal F (unary k F)):=Derives.andI
   (Derives.andL (Derives.andR h)) (Derives.andI (Derives.andR (Derives.andR h)) (weak0 (Derives.eqRefl _)))
 have hr:=Derives.impE (Derives.andR (weak0 (receipt_iff all k legal F (unary k F)))) hpass
 exact Derives.impE (weak0 (local_candidate k (receiptCode all k legal) F)) (Derives.andI (Derives.andL h) hr)

-- Actual projection/lift are instantiated with two formed preprocessors
-- width/mask. Their correctness as κ metadata remains a distinct premise.
-- Original Val is a formed predicate parameter, not a semantic oracle.
def projBody {n:Nat}(width mask:Code 1)(F w:Term n):Term n :=
 projectActual (unary width F) (unary mask F) w
def changedChallengeBody {n:Nat}(width mask:Code 1)(val:Code 2)(F w:Term n):Term n :=
 chooseT (relT val F w) (projBody width mask F w) C0
def changedChallengeCode (width mask:Code 1)(val:Code 2):Code 2 :=
 .compose (changedChallengeBody width mask val (.var 0) (.var 1))
def changedWitnessBody {n:Nat}(width mask:Code 1)(F w:Term n):Term n :=
 liftActual (unary width F) (unary mask F) w
def changedWitnessCode (width mask:Code 1):Code 2 :=
 .compose (changedWitnessBody width mask (.var 0) (.var 1))
def challengeCode (all:Bool)(k legal width mask:Code 1)(val:Code 2):Code 2 :=
 mapCode (fixedCode k) k (receiptCode all k legal) (changedChallengeCode width mask val)
def witnessCode (all:Bool)(k legal width mask:Code 1):Code 2 :=
 mapCode (fixedCode k) k (receiptCode all k legal) (changedWitnessCode width mask)

theorem challenge_expand {n:Nat}(width mask:Code 1)(val:Code 2)(F w:Term n):
 Derives [] (.eq (binary (changedChallengeCode width mask val) F w) (changedChallengeBody width mask val F w)) := by
 let s:Sub 2 n:=Fin.cases F (fun _=>w)
 let body:Term 2:=changedChallengeBody width mask val (.var 0) (.var 1)
 have ht:=Derives.sub s (Derives.ax (Ax.term body):Derives [] (embedOpen (termAxiom body)))
 have he:substTerm s body=changedChallengeBody width mask val F w:=by
   unfold body changedChallengeBody chooseT projBody projectActual relT lessT negT mulT addT
   simp only[subst_binary,subst_unary,subst_ternary,subst_const_zero,subst_succT,substTerm,s]
   rfl
 simpa only[List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,binary,changedChallengeCode,body,s] using ht
theorem witness_expand {n:Nat}(width mask:Code 1)(F w:Term n):
 Derives [] (.eq (binary (changedWitnessCode width mask) F w) (changedWitnessBody width mask F w)) := by
 let s:Sub 2 n:=Fin.cases F (fun _=>w)
 let body:Term 2:=changedWitnessBody width mask (.var 0) (.var 1)
 have ht:=Derives.sub s (Derives.ax (Ax.term body):Derives [] (embedOpen (termAxiom body)))
 have he:substTerm s body=changedWitnessBody width mask F w:=by
   unfold body changedWitnessBody liftActual
   simp only[subst_ternary,subst_unary,substTerm,s]
   rfl
 simpa only[List.map_nil,termAxiom,embedOpen,subst,subst_app_vars,he,binary,changedWitnessCode,body,s] using ht

theorem keep_both_maps {n:Nat}(all:Bool)(k legal width mask:Code 1)(val:Code 2)(F w:Term n):
 Derives [] (.imp (.eq (selectedT all k legal F) F)
  (.and (.eq (binary (challengeCode all k legal width mask val) F w) w)
    (.eq (binary (witnessCode all k legal width mask) F w) w))) := by
 apply Derives.impI
 have h:Derives [.eq (selectedT all k legal F) F] (.eq (selectedT all k legal F) F):=Derives.hyp (by simp)
 exact Derives.andI
  (Derives.impE (weak0 (exact_keep_map k (receiptCode all k legal) (changedChallengeCode width mask val) F w)) h)
  (Derives.impE (weak0 (exact_keep_map k (receiptCode all k legal) (changedWitnessCode width mask) F w)) h)
theorem change_witness {n:Nat}(all:Bool)(k legal width mask:Code 1)(F w:Term n):
 Derives [] (.imp (.not (.eq (selectedT all k legal F) F))
   (.eq (binary (witnessCode all k legal width mask) F w) (changedWitnessBody width mask F w))) := by
 apply Derives.impI
 have h:Derives [.not (.eq (selectedT all k legal F) F)] (.not (.eq (selectedT all k legal F) F)):=Derives.hyp (by simp)
 exact eq_trans_obj (Derives.impE (weak0 (exact_changed_map k (receiptCode all k legal) (changedWitnessCode width mask) F w)) h)
  (weak0 (witness_expand width mask F w))
theorem change_valid_challenge {n:Nat}(all:Bool)(k legal width mask:Code 1)(val:Code 2)(F w:Term n):
 Derives [] (.imp (.and (.not (.eq (selectedT all k legal F) F)) (.eq (relT val F w) C1))
   (.eq (binary (challengeCode all k legal width mask val) F w) (projBody width mask F w))) := by
 apply Derives.impI
 let X:Form n:=.and (.not (.eq (selectedT all k legal F) F)) (.eq (relT val F w) C1)
 have h:Derives [X] X:=Derives.hyp (by simp)
 have hc:=Derives.impE (weak0 (exact_changed_map k (receiptCode all k legal) (changedChallengeCode width mask val) F w)) (Derives.andL h)
 exact eq_trans_obj hc (eq_trans_obj (weak0 (challenge_expand width mask val F w))
   (choose_numeric_from true _ _ _ (Derives.andR h)))
theorem change_invalid_challenge {n:Nat}(all:Bool)(k legal width mask:Code 1)(val:Code 2)(F w:Term n):
 Derives [] (.imp (.and (.not (.eq (selectedT all k legal F) F)) (.eq (relT val F w) C0))
   (.eq (binary (challengeCode all k legal width mask val) F w) C0)) := by
 apply Derives.impI
 let X:Form n:=.and (.not (.eq (selectedT all k legal F) F)) (.eq (relT val F w) C0)
 have h:Derives [X] X:=Derives.hyp (by simp)
 have hc:=Derives.impE (weak0 (exact_changed_map k (receiptCode all k legal) (changedChallengeCode width mask val) F w)) (Derives.andL h)
 exact eq_trans_obj hc (eq_trans_obj (weak0 (challenge_expand width mask val F w))
   (choose_numeric_from false _ _ _ (Derives.andR h)))

#print axioms gate_boolean
#print axioms receipt_expand
#print axioms receipt_rel_exact
#print axioms receipt_iff
#print axioms gate_reject_keeps
#print axioms accepted_candidate
#print axioms challenge_expand
#print axioms witness_expand
#print axioms keep_both_maps
#print axioms change_witness
#print axioms change_valid_challenge
#print axioms change_invalid_challenge

theorem archived_receipt (all:Bool)(k legal:Code 1):Archived.PrintedProvable
 (Archived.closeAll (.and
  (.imp (.eq (relT (receiptCode all k legal) (.var 0:Term 2) (.var 1)) C1) (receiptPassF all k legal (.var 0) (.var 1)))
  (.imp (receiptPassF all k legal (.var 0) (.var 1)) (.eq (relT (receiptCode all k legal) (.var 0) (.var 1)) C1)))) :=
 exact_archived_transfer _ (receipt_iff all k legal (.var 0:Term 2) (.var 1))
theorem archived_gate_keeps (all:Bool)(k legal:Code 1):Archived.PrintedProvable
 (Archived.closeAll (.imp (.eq (gateT all (.var 0:Term 1)) C0) (.eq (selectedT all k legal (.var 0)) (.var 0)))) :=
 exact_archived_transfer _ (gate_reject_keeps all k legal (.var 0:Term 1))
theorem archived_keep_maps (all:Bool)(k legal width mask:Code 1)(val:Code 2):Archived.PrintedProvable
 (Archived.closeAll (.imp (.eq (selectedT all k legal (.var 0:Term 2)) (.var 0))
  (.and (.eq (binary (challengeCode all k legal width mask val) (.var 0) (.var 1)) (.var 1))
        (.eq (binary (witnessCode all k legal width mask) (.var 0) (.var 1)) (.var 1))))) :=
 exact_archived_transfer _ (keep_both_maps all k legal width mask val (.var 0:Term 2) (.var 1))
#print axioms archived_receipt
#print axioms archived_gate_keeps
#print axioms archived_keep_maps
end
end G2188Receipt
