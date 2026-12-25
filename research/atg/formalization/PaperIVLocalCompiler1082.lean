import PaperIVLocalBinaryContrast1081
import BinaryPVCNCompiler

namespace ATG.PaperIVLocal1082
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVIteration
open ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.BinaryPVNamedPower
open ATG.BinaryPVSortedMin ATG.BinaryPVSortedComprehension ATG.BinaryPVRawIteration
open ATG.BinaryPVLiteralGrammar ATG.BinaryPVConcreteBridge ATG.BinaryPVFOL
open ATG.BinaryPVGrammarBits
open ATG.BinaryPVCNCompiler ATG.GrammarVPVSchemes ATG.TwoSorted
open ATG.StandardV0
noncomputable section
local instance (P:Prop):Decidable P:=Classical.propDecidable P
set_option maxHeartbeats 2000000

def clockOf {n:Nat}(a b:Map n):NTerm→Term n
 | .var j=>a j
 | .zero=>z
 | .one=>one
 | .length j=>b j
 | .add t u=>.app clockAdd ![clockOf a b t,clockOf a b u]
 | .mul t u=>.app clockMul ![clockOf a b t,clockOf a b u]

theorem clockOf_exact {n:Nat}(a b:Map n)(x:Args n)(t:NTerm):
 (ATG.BinaryPVFormation.evalTerm (clockOf a b t) x).size =
 value standardStructure (ATG.BinaryPVLiteralGrammar.compileTerm a b t) x := by
 induction t with
 | var j=>rw [standard_value];rfl
 | zero=>rw [standard_value];exact Nat.size_zero
 | one=>rw [standard_value];exact Nat.size_one
 | length j=>rw [standard_value];rfl
 | add t u ht hu =>
   simp only [clockOf,ATG.BinaryPVLiteralGrammar.compileTerm,ATG.BinaryPVFormation.evalTerm]
   rw [eval_vec2,clockAdd_exact]
   simpa only [standard_value,ATG.BinaryPVFormation.evalTerm] using congrArg₂ Nat.add ht hu
 | mul t u ht hu =>
   simp only [clockOf,ATG.BinaryPVLiteralGrammar.compileTerm,ATG.BinaryPVFormation.evalTerm]
   rw [eval_vec2,clockMul_exact]
   simpa only [standard_value,ATG.BinaryPVFormation.evalTerm] using congrArg₂ Nat.mul ht hu

theorem min_actual {n:Nat}(p:Code (n+1))(x:Args n)(P:Nat→Prop)
 (hp:∀ u,evalCode p (ATG.BinaryPVFormation.push u x)=boolNum (P u.size))(c:Nat):
 evalCode (minRaw p) (ATG.BinaryPVFormation.push c x)=minState P c.size := by
 apply raw_iter_exact
 · simp [minState];rfl
 · intro u
   rw [minStep_eval,hp,minState_step]
   by_cases h:P u.size <;>simp [h,boolNum]
 · intro d
   change minState P d.size≤2^(d.size*Nat.size 1)
   rw [Nat.size_one,Nat.mul_one]
   exact minState_bound _ _

theorem min_nonzero (P:Nat→Prop)(k:Nat):
 minState P k≠0 ↔ ∃ j<k,P j := by
 unfold minState
 by_cases h:least k P<k
 · rw [if_pos h]
   exact ⟨fun _=>⟨least k P,h,(least_spec k P 0).2.1 h⟩,fun _=>Nat.ne_of_gt (Nat.two_pow_pos _)⟩
 · rw [if_neg h]
   simp only [ne_eq,not_true_eq_false, false_iff]
   rintro ⟨j,hj,hp⟩
   exact (least_spec k P j).2.2 (by have hh:=least_le k P; omega) hp

def scan {n:Nat}(p:Term (n+1))(c:Term n):Term n :=
 nzT (.app (minRaw (.compose p)) (Fin.cases c Term.var))

theorem scan_exact {n:Nat}(p:Term (n+1))(c:Term n)(x:Args n)(P:Nat→Prop)
 (hp:∀ u,ATG.BinaryPVFormation.evalTerm p (ATG.BinaryPVFormation.push u x)=boolNum (P u.size)):
 ATG.BinaryPVFormation.evalTerm (scan p c) x=boolNum (∃ j<(ATG.BinaryPVFormation.evalTerm c x).size,P j) := by
 change evalCode nzCode (fun _=>evalCode (minRaw (.compose p))
   (fun j=>ATG.BinaryPVFormation.evalTerm (Fin.cases c Term.var j) x))=_
 have he:(fun j=>ATG.BinaryPVFormation.evalTerm (Fin.cases c Term.var j) x)=
   ATG.BinaryPVFormation.push (ATG.BinaryPVFormation.evalTerm c x) x := by
   funext j;cases j using Fin.cases <;>rfl
 rw [he,nz_exact,min_actual (.compose p) x P (fun u=>hp u),boolNum_if]
 by_cases h:minState P (ATG.BinaryPVFormation.evalTerm c x).size=0
 · rw [if_pos h,if_neg (fun hh=>((min_nonzero _ _).mpr hh) h)]
 · rw [if_neg h,if_pos ((min_nonzero _ _).mp h)]

def test {n:Nat}(a b:Map n):Formula→Term n
 | .falsum=>z
 | .truth=>one
 | .eq t u=>eqT (ATG.BinaryPVLiteralGrammar.compileTerm a b t) (ATG.BinaryPVLiteralGrammar.compileTerm a b u)
 | .strEq i j=>eqT (b i) (b j)
 | .le t u=>leT (ATG.BinaryPVLiteralGrammar.compileTerm a b t) (ATG.BinaryPVLiteralGrammar.compileTerm a b u)
 | .bit t i=>bitT (b i) (ATG.BinaryPVLiteralGrammar.compileTerm a b t)
 | .not p=>notT (test a b p)
 | .and p q=>andT (test a b p) (test a b q)
 | .or p q=>orT (test a b p) (test a b q)
 | .implies p q=>impT (test a b p) (test a b q)
 | .allLE t p=>notT (scan (notT (test (bindMap a) (liftMap b) p))
      (.app clockAdd ![clockOf a b t,one]))
 | .someLE t p=>scan (test (bindMap a) (liftMap b) p)
      (.app clockAdd ![clockOf a b t,one])

theorem not_eval {n:Nat}(p:Term n)(x:Args n)(P:Prop)
 (h:ATG.BinaryPVFormation.evalTerm p x=boolNum P):
 ATG.BinaryPVFormation.evalTerm (notT p) x=boolNum (¬P) := by
 change evalCode notCode (fun _=>ATG.BinaryPVFormation.evalTerm p x)=_
 rw [not_exact,h]
 by_cases hp:P <;> simp [boolNum,hp]

theorem test_exact (p:Formula):
 ∀ {n:Nat}(a b:Map n)(x:Args n),
 ATG.BinaryPVFormation.evalTerm (test a b p) x=
 boolNum (Eval stdCanonical (nEnv standardBridge x a) (sEnv standardBridge x b) p) := by
 induction p with
 | falsum=>intros;simp [test,Eval,boolNum,z,ATG.BinaryPVFormation.evalTerm,evalCode]
 | truth=>intros;simp [test,Eval,boolNum,one,succ,z,ATG.BinaryPVFormation.evalTerm,evalCode]
 | eq t u =>
   intro n a b x
   change evalCode eqCode (fun j=>ATG.BinaryPVFormation.evalTerm (![ATG.BinaryPVLiteralGrammar.compileTerm a b t,ATG.BinaryPVLiteralGrammar.compileTerm a b u] j) x)=_
   rw [eval_vec2,eq_exact,boolNum_if,←standard_value,←standard_value,term_exact standardBridge,term_exact standardBridge]
   apply if_congr <;> rfl
 | strEq i j =>
   intro n a b x
   change evalCode eqCode (fun k=>ATG.BinaryPVFormation.evalTerm (![b i,b j] k) x)=_
   rw [eval_vec2,eq_exact,boolNum_if]
   change (if ATG.BinaryPVFormation.evalTerm (b i) x=ATG.BinaryPVFormation.evalTerm (b j) x then 1 else 0)=(if stdStr (value standardStructure (b i) x)=stdStr (value standardStructure (b j) x) then 1 else 0)
   rw [standard_value,standard_value,stdStr_inj.eq_iff]
   split <;> simp_all
 | le t u =>
   intro n a b x
   change evalCode leCode (fun j=>ATG.BinaryPVFormation.evalTerm (![ATG.BinaryPVLiteralGrammar.compileTerm a b t,ATG.BinaryPVLiteralGrammar.compileTerm a b u] j) x)=_
   rw [eval_vec2,le_exact,boolNum_if,←standard_value,←standard_value,term_exact standardBridge,term_exact standardBridge]
   apply if_congr <;> rfl
 | bit t i =>
   intro n a b x
   change evalCode bitCode (fun j=>ATG.BinaryPVFormation.evalTerm (![b i,ATG.BinaryPVLiteralGrammar.compileTerm a b t] j) x)=_
   rw [eval_vec2,raw_bit_bool,←standard_value,term_exact standardBridge]
   rw [←standard_value]
   rfl
 | not p ih=>intros;apply not_eval;exact ih _ _ _
 | and p q hp hq =>
   intro n a b x
   change ATG.BinaryPVFormation.evalTerm (test a b p) x*ATG.BinaryPVFormation.evalTerm (test a b q) x=_
   rw [hp,hq]
   simp only [Eval]
   by_cases h:Eval stdCanonical (nEnv standardBridge x a) (sEnv standardBridge x b) p <;>
    by_cases h':Eval stdCanonical (nEnv standardBridge x a) (sEnv standardBridge x b) q <;>simp [boolNum,h,h']
 | or p q hp hq =>
   intro n a b x
   change evalCode nzCode (fun _=>ATG.BinaryPVFormation.evalTerm (test a b p) x+ATG.BinaryPVFormation.evalTerm (test a b q) x)=_
   rw [nz_exact,hp,hq]
   simp only [Eval]
   by_cases h:Eval stdCanonical (nEnv standardBridge x a) (sEnv standardBridge x b) p <;>
    by_cases h':Eval stdCanonical (nEnv standardBridge x a) (sEnv standardBridge x b) q <;>simp [boolNum,h,h']
 | implies p q hp hq =>
   intro n a b x
   change evalCode nzCode (fun _=>evalCode notCode (fun _=>ATG.BinaryPVFormation.evalTerm (test a b p) x)+ATG.BinaryPVFormation.evalTerm (test a b q) x)=_
   rw [nz_exact,not_exact,hp,hq]
   simp only [Eval]
   by_cases h:Eval stdCanonical (nEnv standardBridge x a) (sEnv standardBridge x b) p <;>
    by_cases h':Eval stdCanonical (nEnv standardBridge x a) (sEnv standardBridge x b) q <;>simp [boolNum,h,h']
 | allLE t p ih =>
   intro n a b x
   let P:=fun j=>¬Eval stdCanonical (ATG.TwoSorted.push j (nEnv standardBridge x a)) (sEnv standardBridge x b) p
   have hh:∀ u,ATG.BinaryPVFormation.evalTerm (notT (test (bindMap a) (liftMap b) p)) (ATG.BinaryPVFormation.push u x)=boolNum (P u.size):=by
     intro u;apply not_eval
     rw [ih]
     change boolNum (Eval stdCanonical (nEnv standardBridge (extend u x) (bindMap a)) (sEnv standardBridge (extend u x) (liftMap b)) p)=_
     rw [n_bind,s_lift]
     rfl
   have hc:(ATG.BinaryPVFormation.evalTerm (.app clockAdd ![clockOf a b t,one]) x).size=
       Nat.succ (ATG.TwoSorted.evalTerm stdCanonical (nEnv standardBridge x a) (sEnv standardBridge x b) t):=by
     change (evalCode clockAdd (fun j=>ATG.BinaryPVFormation.evalTerm (![clockOf a b t,one] j) x)).size=_
     rw [eval_vec2,clockAdd_exact,clockOf_exact,term_exact standardBridge]
     change Nat.add _ (Nat.size 1)=Nat.succ _
     rw [Nat.size_one];rfl
   change ATG.BinaryPVFormation.evalTerm (notT (scan (notT (test (bindMap a) (liftMap b) p)) (.app clockAdd ![clockOf a b t,one]))) x=_
   rw [show ATG.BinaryPVFormation.evalTerm (notT (scan (notT (test (bindMap a) (liftMap b) p)) (.app clockAdd ![clockOf a b t,one]))) x=
       boolNum (¬∃ j<(ATG.BinaryPVFormation.evalTerm (.app clockAdd ![clockOf a b t,one]) x).size,P j) from
       not_eval _ _ _ (scan_exact _ _ _ P hh),hc]
   apply congrArg boolNum
   apply propext
   simp only [P,Eval]
   push_neg
   exact forall_congr' (fun j=>by have h:stdCanonical.le j (ATG.TwoSorted.evalTerm stdCanonical (nEnv standardBridge x a) (sEnv standardBridge x b) t) ↔ Nat.lt j (Nat.succ (ATG.TwoSorted.evalTerm stdCanonical (nEnv standardBridge x a) (sEnv standardBridge x b) t)) := Nat.lt_succ_iff.symm; rw [h];rfl)
 | someLE t p ih =>
   intro n a b x
   let P:=fun j=>Eval stdCanonical (ATG.TwoSorted.push j (nEnv standardBridge x a)) (sEnv standardBridge x b) p
   have hh:∀ u,ATG.BinaryPVFormation.evalTerm (test (bindMap a) (liftMap b) p) (ATG.BinaryPVFormation.push u x)=boolNum (P u.size):=by
     intro u
     rw [ih]
     change boolNum (Eval stdCanonical (nEnv standardBridge (extend u x) (bindMap a)) (sEnv standardBridge (extend u x) (liftMap b)) p)=_
     rw [n_bind,s_lift];rfl
   have hc:(ATG.BinaryPVFormation.evalTerm (.app clockAdd ![clockOf a b t,one]) x).size=
       Nat.succ (ATG.TwoSorted.evalTerm stdCanonical (nEnv standardBridge x a) (sEnv standardBridge x b) t):=by
     change (evalCode clockAdd (fun j=>ATG.BinaryPVFormation.evalTerm (![clockOf a b t,one] j) x)).size=_
     rw [eval_vec2,clockAdd_exact,clockOf_exact,term_exact standardBridge]
     change Nat.add _ (Nat.size 1)=Nat.succ _
     rw [Nat.size_one];rfl
   rw [test,scan_exact _ _ _ P hh,hc]
   apply congrArg boolNum
   apply propext
   simp only [P,Eval,Nat.lt_succ_iff]
   rfl

#print axioms clockOf_exact
#print axioms min_actual
#print axioms min_nonzero
#print axioms scan_exact
#print axioms not_eval
#print axioms test_exact
end
end ATG.PaperIVLocal1082
