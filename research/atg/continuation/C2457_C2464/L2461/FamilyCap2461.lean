import FamilyFold2461
import PaperIIConePack
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII ATG.C2438 ATG.C2430 G2436 G2444
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVProof ATG.NativeSharpCode2428
noncomputable section

theorem budget_drop_le (fs:List CNF)(i:Nat):Selector.budget (fs.drop i)≤Selector.budget fs := by
 induction fs generalizing i with
 | nil=>simp [Selector.budget]
 | cons f fs ih=>
   cases i with
   | zero=>rfl
   | succ i=>simp only [List.drop_succ_cons,Selector.budget]; exact (ih i).trans (Nat.le_add_left _ _)

def familyCap {n}(B:Term n):Term n :=
 addClock (addClock B (cClock 6))
   (mulClock B (addClock
      (mulClock (addClock B (cClock 3))
        (addClock (mulClock (cClock 3) (addClock B one)) (cClock 6)))
      (cClock 6)))

theorem familyCap_exact {n}(B:Term n)(x:Args n):
 (evalTerm (familyCap B) x).size=
 let b:=(evalTerm B x).size
 b+6+b*((b+3)*(3*(b+1)+6)+6) := by
 unfold familyCap
 simp only [addClock_exact,mulClock_exact,cClock_exact,show (evalTerm (one:Term n) x).size=1 from Nat.size_one]

theorem familyCap_covers {n}(B:Term n)(x:Args n)(fs:List CNF)
 (hb:Selector.budget fs≤(evalTerm B x).size)(j:Nat):
 (rawBody (familySuffix fs j)).length≤(evalTerm (familyCap B) x).size := by
 let b:=(evalTerm B x).size
 let f:=fs.drop (fs.length-j)
 have h:Selector.budget f≤b:=(budget_drop_le _ _).trans hb
 have hc:=Selector.family_resource f b h
 have hlen:=Selector.family_length_count f
 have hh:f.length*((b+3)*(3*(b+1)+6)+6)≤b*((b+3)*(3*(b+1)+6)+6):=Nat.mul_le_mul_right _ (hlen.trans h)
 rw [familyCap_exact]
 change Selector.rawLength (Selector.family f)≤b+6+b*((b+3)*(3*(b+1)+6)+6)
 omega

theorem budget_eq_sum (fs:List CNF):Selector.budget fs=(fs.map (fun f=>(encodeCNF f).length)).sum:=by
 induction fs with
 | nil=>rfl
 | cons f fs ih=>simp [Selector.budget,ih]

theorem budget_frame (fs:List CNF):
 Selector.budget fs≤(ConePack.encode (fs.map encodeCNF)).length := by
 rw [budget_eq_sum,ConePack.encode_exact,List.map_map]
 change (List.map (fun f=>(encodeCNF f).length) fs).sum ≤ 2*(List.map (fun f=>(encodeCNF f).length) fs).sum+2*(fs.map encodeCNF).length+1
 omega
#print axioms familyCap_covers
#print axioms budget_frame
end
end ATG.PaperII.RawGuard2461
