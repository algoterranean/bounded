import LiftLoop2469
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII ATG.C2438 ATG.C2430 G2436 G2444
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVIteration ATG.BinaryPVCompare ATG.BinaryPVProof ATG.NativeSharpCode2428
noncomputable section

def liftBound {n}(frame witness:Term n):Code (n+1) :=
 let c:=addClock (wordClock (liftTerm witness)) (mulClock (cClock 2) (liftTerm frame))
 .compose (mul two (sh c one))

def liftFamilyTerm {n}(lookup:Code (n+1))(count frame selected witness:Term n):Term n :=
 .app (iterCode (.compose witness) (liftStep lookup count frame (familyCap frame) selected)
    (liftBound frame witness)) (Fin.cases (prefixTerm frame count) Term.var)

theorem familyCap_ge {n}(frame:Term n)(x:Args n):
 (evalTerm frame x).size≤(evalTerm (familyCap frame) x).size:=by
 rw [familyCap_exact];dsimp only;omega

theorem liftFamilyTerm_exact {n}(lookup:Code (n+1))(count frame selected witness:Term n)
 (x:Args n)(fs:List CNF)(sel:Nat)(w:Word)
 (hc:evalTerm count x=fs.length)
 (hframe:Selector.budget fs≤(evalTerm frame x).size)
 (hsel:evalTerm selected x=sel)
 (hw:evalTerm witness x=markNum w)
 (hl:∀ i (hi:i<fs.length),evalCode lookup (push i x)=markNum (rawBody fs[i])):
 evalTerm (liftFamilyTerm lookup count frame selected witness) x=markNum (Selector.familyInject fs sel w) := by
 have hfl:fs.length≤(evalTerm frame x).size:=(Selector.family_length_count fs).trans hframe
 have hclk:(evalTerm (prefixTerm frame count) x).size=fs.length:=by
   rw [prefixTerm_exact,G2428.size_bits,ATG.AdviceNative2431.prefix_paid_length]
   · exact hc
   · rw [hc,←G2428.size_bits];exact hfl
 have hstep:=liftStage_exact lookup count frame (familyCap frame) selected witness x fs sel w hc hfl
   (familyCap_covers frame x fs hframe) (hframe.trans (familyCap_ge frame x)) hsel hw hl
 unfold liftFamilyTerm
 change evalCode (iterCode (.compose witness) (liftStep lookup count frame (familyCap frame) selected)
    (liftBound frame witness)) (fun i=>evalTerm (Fin.cases (prefixTerm frame count) Term.var i) x)=_
 have hargs:(fun i=>evalTerm (Fin.cases (prefixTerm frame count) Term.var i) x)=push (evalTerm (prefixTerm frame count) x) x:=by
   funext i;cases i using Fin.cases <;>rfl
 rw [hargs,iter_eval,hstep,hclk,liftSuffix_done _ _ _ _ (Nat.le_refl _)]
 intro d
 rw [hstep]
 have hb:=liftSuffix_length fs sel d.size w
 have h0:(rawBody (familySuffix fs d.size)).length≤(evalTerm (familyCap frame) x).size:=familyCap_covers _ _ _ hframe _
 let C:=addClock (wordClock (liftTerm witness)) (mulClock (cClock 2) (liftTerm frame))
 change markNum (liftSuffix fs sel w d.size)≤evalTerm (mul two (sh C one)) (push d x)
 change markNum (liftSuffix fs sel w d.size)≤2*2^((evalTerm C (push d x)).size*(Nat.size 1))
 have hc':(evalTerm C (push d x)).size=w.length+2*(evalTerm frame x).size:=by
   rw [addClock_exact,mulClock_exact,cClock_exact,lift_exact,wordClock_exact _ _ _ (by rw [lift_exact,hw])]
 rw [hc',Nat.size_one,Nat.mul_one]
 have hm:=Nat.lt_size_self (markNum (liftSuffix fs sel w d.size))
 rw [markSize] at hm
 exact hm.le.trans (by
   rw [show 2*2^(w.length+2*(evalTerm frame x).size)=2^(w.length+2*(evalTerm frame x).size+1) by rw [pow_succ];ac_rfl]
   exact Nat.pow_le_pow_right (by decide) (by omega))

#print axioms liftFamilyTerm_exact
end
end ATG.PaperII.RawGuard2461
