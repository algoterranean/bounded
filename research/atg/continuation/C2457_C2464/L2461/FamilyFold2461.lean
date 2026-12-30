import FullDisj2461
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII ATG.C2438 ATG.C2430 G2436 G2444
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVIteration ATG.BinaryPVCompare ATG.BinaryPVProof ATG.NativeSharpCode2428
open ATG.PaperII.FormedLiteral2445
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- Reverse row traversal reproduces the historical right-associated family,
not just a SAT-equivalent selector formula. -/
def familyStep {n} (lookup:Code (n+1)) (count:Term n):Code (n+2) :=
 let c:=liftTerm (liftTerm count)
 let pos:Term (n+2):=.var 1
 let revIdx:=subTerm (subTerm c one) pos
 let F:Term (n+2):=.app lookup (Fin.cases revIdx (fun i=>.var i.succ.succ))
 .compose (chooseT (ltT pos c) (actualDisjTerm F (.var 0)) (.var 0))

def familySuffix (fs:List CNF)(j:Nat):CNF:=Selector.family (fs.drop (fs.length-j))

theorem family_suffix_step (fs:List CNF)(j:Nat)(h:j<fs.length):
 familySuffix fs (j+1)=Selector.disj fs[fs.length-1-j] (familySuffix fs j) := by
 have hi:fs.length-1-j<fs.length:=by omega
 have he:fs.length-(j+1)=fs.length-1-j:=by omega
 have hh:fs.length-j=fs.length-1-j+1:=by omega
 unfold familySuffix
 rw [he,hh]
 rw [List.drop_eq_getElem_cons hi]
 rfl

theorem family_suffix_done (fs:List CNF)(j:Nat)(h:fs.length≤j):
 familySuffix fs j=Selector.family fs:=by simp [familySuffix,Nat.sub_eq_zero_of_le h]

theorem familyStage_exact {n} (lookup:Code (n+1))(count:Term n)(x:Args n)(fs:List CNF)
 (hc:evalTerm count x=fs.length)
 (hl:∀ i (hi:i<fs.length),evalCode lookup (push i x)=markNum (rawBody fs[i])):
 ∀ j,stage (.compose (constWord (rawBody [[]]))) (familyStep lookup count) x j=
 markNum (rawBody (familySuffix fs j)) := by
 intro j
 induction j with
 | zero=>
   rw [show familySuffix fs 0=[[]] by simp [familySuffix,Selector.family]]
   exact constWord_exact _ _
 | succ j ih=>
   let prev:=stage (.compose (constWord (rawBody [[]]))) (familyStep lookup count) x j
   let args:=stepArgs prev j x
   let c:=liftTerm (liftTerm count)
   let pos:Term (n+2):=.var 1
   let revIdx:=subTerm (subTerm c one) pos
   let F:Term (n+2):=.app lookup (Fin.cases revIdx (fun i=>.var i.succ.succ))
   have hC:evalTerm c args=fs.length:=by
     change evalTerm (liftTerm (liftTerm count)) (push prev (push j x))=fs.length
     rw [lift_exact,lift_exact,hc]
   change evalTerm (chooseT (ltT pos c) (actualDisjTerm F (.var 0)) (.var 0)) args=_
   rw [chooseTerm_exact,lt_exact,hC]
   change (if boolNum (j<fs.length)=0 then prev else evalTerm (actualDisjTerm F (.var 0)) args)=_
   by_cases h:j<fs.length
   · rw [(boolNum_true _).mpr h,if_neg (by decide),family_suffix_step fs j h]
     have hF:evalTerm F args=markNum (rawBody fs[fs.length-1-j]):=by
       have hi:fs.length-1-j<fs.length:=by omega
       have hi':evalTerm revIdx args=fs.length-1-j:=by rw [subTerm_exact,subTerm_exact,hC];rfl
       change evalCode lookup _=_
       have hargs:(fun i=>evalTerm (Fin.cases revIdx (fun j=>.var j.succ.succ) i) args)=push (fs.length-1-j) x:=by
         funext i
         cases i using Fin.cases
         · exact hi'
         · rfl
       rw [hargs,hl _ hi]
     exact actualDisjTerm_exact F (.var 0) args _ _ hF ih
   · rw [(boolNum_false _).mpr h,if_pos rfl,show prev=markNum (rawBody (familySuffix fs j)) from ih]
     rw [family_suffix_done _ _ (by omega),family_suffix_done _ _ (by omega)]

def familyBound {n} (cap:Term n):Code (n+1):=
 .compose (mul two (sh (liftTerm cap) one))
def familyTerm {n} (lookup:Code (n+1))(count clock cap:Term n):Term n:=
 .app (iterCode (.compose (constWord (rawBody [[]]))) (familyStep lookup count) (familyBound cap))
   (Fin.cases clock Term.var)

theorem familyTerm_exact {n} (lookup:Code (n+1))(count clock cap:Term n)(x:Args n)(fs:List CNF)
 (hc:evalTerm count x=fs.length)
 (hclock:(evalTerm clock x).size=fs.length)
 (hl:∀ i (hi:i<fs.length),evalCode lookup (push i x)=markNum (rawBody fs[i]))
 (hcap:∀ j,(rawBody (familySuffix fs j)).length≤(evalTerm cap x).size):
 evalTerm (familyTerm lookup count clock cap) x=markNum (rawBody (Selector.family fs)) := by
 change evalCode (iterCode (.compose (constWord (rawBody [[]]))) (familyStep lookup count) (familyBound cap))
    (fun i=>evalTerm (Fin.cases clock Term.var i) x)=_
 have hargs:(fun i=>evalTerm (Fin.cases clock Term.var i) x)=push (evalTerm clock x) x:=by
   funext i;cases i using Fin.cases <;>rfl
 rw [hargs,iter_eval,familyStage_exact _ _ _ _ hc hl,hclock,family_suffix_done _ _ (Nat.le_refl _)]
 intro d
 rw [familyStage_exact _ _ _ _ hc hl]
 have h:=Nat.lt_size_self (markNum (rawBody (familySuffix fs d.size)))
 rw [markSize] at h
 change markNum (rawBody (familySuffix fs d.size))≤evalTerm (mul two (sh (liftTerm cap) one)) (push d x)
 change markNum (rawBody (familySuffix fs d.size))≤2*2^((evalTerm (liftTerm cap) (push d x)).size*(Nat.size 1))
 rw [Nat.size_one]
 rw [lift_exact,Nat.mul_one]
 exact h.le.trans (by
   rw [show 2*2^(evalTerm cap x).size=2^((evalTerm cap x).size+1) by rw [pow_succ];ac_rfl]
   exact Nat.pow_le_pow_right (by decide) (by have hh:=hcap d.size;omega))
#print axioms familyTerm_exact
end
end ATG.PaperII.RawGuard2461
