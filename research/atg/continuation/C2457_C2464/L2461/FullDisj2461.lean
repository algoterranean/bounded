import WidthFormed2461
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII ATG.C2438 ATG.C2430 G2436 G2444
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVProof ATG.NativeSharpCode2428
noncomputable section

theorem physical_width_bound (f:CNF):formulaWidth f≤(rawBody f).length := by
 have h:=widthStage_bound (markNum (rawBody f)) ((rawBody f).length/3)
 have h1:=h.1
 unfold widthStage at h1
 rw [cappedTokens_exact,actual_width_scan,markClock] at h1
 omega

def maxTerm {n}(a b:Term n):Term n:=chooseT (ltT a b) b a
theorem maxTerm_exact {n}(a b:Term n)(x:Args n):
 evalTerm (maxTerm a b) x=max (evalTerm a x) (evalTerm b x):=by
 rw [maxTerm,chooseTerm_exact,lt_exact]
 by_cases h:evalTerm a x<evalTerm b x
 · rw [(boolNum_true _).mpr h,if_neg (by decide),Nat.max_eq_right h.le]
 · rw [(boolNum_false _).mpr h,if_pos rfl,Nat.max_eq_left (by omega)]

def actualDisjTerm {n} (F G:Term n):Term n :=
 disjTerm F G (maxTerm (widthTerm F) (widthTerm G))
  (addClock (addClock (wordClock F) (wordClock G)) one)

theorem actualDisjTerm_exact {n}(F G:Term n)(x:Args n)(f g:CNF)
 (hf:evalTerm F x=markNum (rawBody f))(hg:evalTerm G x=markNum (rawBody g)):
 evalTerm (actualDisjTerm F G) x=markNum (rawBody (Selector.disj f g)) := by
 unfold actualDisjTerm
 have hs:evalTerm (maxTerm (widthTerm F) (widthTerm G)) x=Selector.idx f g:=by
   rw [maxTerm_exact,widthTerm_exact _ _ _ hf,widthTerm_exact _ _ _ hg];rfl
 apply disjTerm_exact _ _ _ _ _ _ _ hf hg hs
 rw [hs,addClock_exact,addClock_exact,wordClock_exact _ _ _ hf,wordClock_exact _ _ _ hg]
 rw [show (evalTerm (one:Term n) x).size=1 by exact Nat.size_one]
 change max (formulaWidth f) (formulaWidth g)+1≤(rawBody f).length+(rawBody g).length+1
 have hF:=physical_width_bound f
 have hG:=physical_width_bound g
 omega
#print axioms actualDisjTerm_exact
end
end ATG.PaperII.RawGuard2461
