import RawGuard2461
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII ATG.C2438 ATG.C2430 G2436 G2444
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVProof ATG.NativeSharpCode2428
open ATG.PaperII.FormedConcat2445 ATG.PaperII.FormedLiteral2445
noncomputable section

def disjTerm {n} (F G selector cap:Term n):Term n :=
 appendT (appendT (guardTerm F selector one cap) (guardTerm G selector z cap))
   (clauseTerm cap [(selector,one),(selector,z)])

theorem disjTerm_exact {n} (F G selector cap:Term n) (x:Args n) (f g:CNF)
 (hf:evalTerm F x=markNum (rawBody f))(hg:evalTerm G x=markNum (rawBody g))
 (hs:evalTerm selector x=Selector.idx f g)(hc:evalTerm selector x+1≤(evalTerm cap x).size):
 evalTerm (disjTerm F G selector cap) x=markNum (rawBody (Selector.disj f g)) := by
 have h1:=guardTerm_exact F selector one cap x f hf hc
 have h2:=guardTerm_exact G selector z cap x g hg hc
 have h3:=clauseTerm_exact cap [(selector,one),(selector,z)] x (by
   intro l hl
   simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
   rcases hl with rfl|rfl <;> exact hc)
 unfold disjTerm
 rw [appendT_exact _ _ _ _ _ (appendT_exact _ _ _ _ _ h1 h2) h3]
 simp [rawBody,Selector.disj,Selector.sel,evalLiteral,hs,show evalTerm (one:Term n) x=1 by rfl,show evalTerm (z:Term n) x=0 by rfl]
#print axioms disjTerm_exact
end
end ATG.PaperII.RawGuard2461
