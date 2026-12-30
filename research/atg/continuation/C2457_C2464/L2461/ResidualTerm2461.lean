import FamilyCap2461
import BatchResidual
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII ATG.PaperII.BatchModel ATG.C2438 ATG.C2430 G2436 G2444
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVProof ATG.NativeSharpCode2428
noncomputable section

theorem residual_family (fs:List CNF):
 residual (fs.map encodeCNF) =
 match fs with
 | [f]=>encodeCNF f
 | _=>encodeCNF (Selector.family fs) := by
 cases fs with
 | nil=>rfl
 | cons f fs=>
   cases fs with
   | nil=>rfl
   | cons g fs=>
     have h:∀ f:CNF,parsed (encodeCNF f)=f:=by intro f; rw [parsed,RawParser.parse_complete];rfl
     simp [residual,List.map_map,Function.comp_def,h]

def residualTerm (count:Term 1)(lookup:Code 2):Term 1 :=
 let raw:Term 1:=.var 0
 let cap:=wordClock raw
 let clk:=prefixTerm cap count
 chooseT (eqT count one) (.app lookup ![z,raw])
   (familyTerm lookup count clk (familyCap cap))

theorem residualTerm_exact (count:Term 1)(lookup:Code 2)(fs:List CNF)
 (x:Args 1)
 (hx:x 0=markNum (ConePack.encode (fs.map encodeCNF)))
 (hc:evalTerm count x=fs.length)
 (hl:∀ i (hi:i<fs.length),evalCode lookup (push i x)=markNum (rawBody fs[i])):
 (evalTerm (residualTerm count lookup) x).bits=residual (fs.map encodeCNF) := by
 let raw:Term 1:=.var 0
 let cap:=wordClock raw
 let clk:=prefixTerm cap count
 have hcap:(evalTerm cap x).size=(ConePack.encode (fs.map encodeCNF)).length:=wordClock_exact _ _ _ hx
 have hbound:fs.length≤(evalTerm cap x).size:=by
   rw [hcap]
   have he:=ConePack.encode_ge (fs.map encodeCNF)
   simp at he;omega
 have hclk:(evalTerm clk x).size=fs.length:=by
   change (evalTerm (prefixTerm cap count) x).size=_
   rw [prefixTerm_exact,G2428.size_bits,ATG.AdviceNative2431.prefix_paid_length,hc]
   rw [←G2428.size_bits,hc];exact hbound
 have fam:=familyTerm_exact lookup count clk (familyCap cap) x fs hc hclk hl
   (familyCap_covers cap x fs (by rw [hcap];exact budget_frame fs))
 have hs:evalTerm (.app lookup ![z,raw]) x=evalCode lookup (push 0 x):=by
   change evalCode lookup _=_
   congr 1
   funext i
   cases i using Fin.cases with
   | zero=>rfl
   | succ i=>have hi:i=0:=Fin.eq_zero i;subst i;rfl
 unfold residualTerm
 rw [chooseTerm_exact,eqT_value,hc]
 change (if (if fs.length=1 then 1 else 0)=0 then evalTerm (familyTerm lookup count clk (familyCap cap)) x else evalTerm (.app lookup ![z,raw]) x).bits=_
 rw [fam,hs,residual_family]
 cases fs with
 | nil=>simp only [List.length_nil,reduceCtorEq,if_false,if_true,marked_bits];rfl
 | cons f fs=>
   cases fs with
   | nil=>simp only [List.length_singleton,if_true,if_false,one_ne_zero]
          rw [hl 0 (by simp),marked_bits];rfl
   | cons g fs=>simp [marked_bits,encodeCNF,rawBody]
#print axioms residualTerm_exact
end
end ATG.PaperII.RawGuard2461
