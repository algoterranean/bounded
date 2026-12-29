import ActualResidual2461
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII ATG.C2438 ATG.C2430 G2436 G2444
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVIteration ATG.BinaryPVCompare ATG.BinaryPVProof ATG.NativeSharpCode2428
open ATG.PaperII.FormedConcat2445 ATG.PaperII.FormedLiteral2445
noncomputable section

/-- Exact arbitrary prefix of the existing genuine family renderer. -/
theorem familyTerm_prefix_exact {n} (lookup:Code (n+1))(count clock cap:Term n)(x:Args n)(fs:List CNF)
 (hc:evalTerm count x=fs.length)
 (hl:∀ i (hi:i<fs.length),evalCode lookup (push i x)=markNum (rawBody fs[i]))
 (hcap:∀ j,(rawBody (familySuffix fs j)).length≤(evalTerm cap x).size):
 evalTerm (familyTerm lookup count clock cap) x=
 markNum (rawBody (familySuffix fs (evalTerm clock x).size)) := by
 change evalCode (iterCode (.compose (constWord (rawBody [[]]))) (familyStep lookup count) (familyBound cap))
    (fun i=>evalTerm (Fin.cases clock Term.var i) x)=_
 have hargs:(fun i=>evalTerm (Fin.cases clock Term.var i) x)=push (evalTerm clock x) x:=by
   funext i;cases i using Fin.cases <;>rfl
 rw [hargs,iter_eval,familyStage_exact _ _ _ _ hc hl]
 intro d
 rw [familyStage_exact _ _ _ _ hc hl]
 have h:=Nat.lt_size_self (markNum (rawBody (familySuffix fs d.size)))
 rw [markSize] at h
 change markNum (rawBody (familySuffix fs d.size))≤evalTerm (mul two (sh (liftTerm cap) one)) (push d x)
 change markNum (rawBody (familySuffix fs d.size))≤2*2^((evalTerm (liftTerm cap) (push d x)).size*(Nat.size 1))
 rw [Nat.size_one,lift_exact,Nat.mul_one]
 exact h.le.trans (by
   rw [show 2*2^(evalTerm cap x).size=2^((evalTerm cap x).size+1) by rw [pow_succ];ac_rfl]
   exact Nat.pow_le_pow_right (by decide) (by have hh:=hcap d.size;omega))

def zerosTerm {n}(clock:Term n):Term n :=
 concatTerm (.compose (constWord [false])) clock (cClock 1)
theorem zerosTerm_exact {n}(clock:Term n)(x:Args n):
 evalTerm (zerosTerm clock) x=markNum (List.replicate (evalTerm clock x).size false) := by
 have h:=concatTerm_exact (.compose (constWord [false])) clock (cClock 1) x (fun _=>[false])
   (fun j=>constWord_exact _ _) (fun j=>by rw [cClock_exact];simp)
 unfold zerosTerm
 rw [h,constant_stream]
 induction (evalTerm clock x).size with
 | zero=>rfl
 | succ i ih=>
   simp only [List.replicate_succ,List.flatten_cons]
   have h':((List.replicate i [false]).flatten)=List.replicate i false := by
     induction i with
     | zero=>rfl
     | succ i hi=>simp [List.replicate_succ,hi]
   rw [h']
   rfl

def injectTerm {n}(a sel b cap:Term n):Term n :=
 let pad:=prefixTerm cap (subTerm sel (len (wordClock a)))
 appendT (appendT a (zerosTerm pad)) (chooseT b (constWord [true]) (constWord [false]))

theorem injectTerm_exact {n}(a sel b cap:Term n)(x:Args n)(w:Word)
 (ha:evalTerm a x=markNum w)(hc:evalTerm sel x≤(evalTerm cap x).size):
 evalTerm (injectTerm a sel b cap) x=markNum (Selector.inject w (evalTerm sel x) (decide (evalTerm b x≠0))) := by
 let pad:=prefixTerm cap (subTerm sel (len (wordClock a)))
 have hp:(evalTerm pad x).size=evalTerm sel x-w.length := by
   change (evalTerm (prefixTerm cap (subTerm sel (len (wordClock a)))) x).size=_
   rw [prefixTerm_exact,G2428.size_bits,ATG.AdviceNative2431.prefix_paid_length]
   · rw [subTerm_exact];change evalTerm sel x-(evalTerm (wordClock a) x).size=_;rw [wordClock_exact _ _ _ ha]
   · rw [subTerm_exact,←G2428.size_bits];omega
 have hz:=zerosTerm_exact pad x
 rw [hp] at hz
 have hb:evalTerm (chooseT b (constWord [true]) (constWord [false])) x=
   markNum [decide (evalTerm b x≠0)]:=by
   rw [chooseTerm_exact,constWord_exact,constWord_exact]
   by_cases h:evalTerm b x=0 <;>simp [h]
 change evalTerm (appendT (appendT a (zerosTerm pad)) (chooseT b (constWord [true]) (constWord [false]))) x=_
 exact appendT_exact _ _ _ _ _ (appendT_exact _ _ _ _ _ ha hz) hb

#print axioms familyTerm_prefix_exact
#print axioms injectTerm_exact
end
end ATG.PaperII.RawGuard2461
