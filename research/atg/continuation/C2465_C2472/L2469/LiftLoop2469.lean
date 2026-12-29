import LiftSemantic2469
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII ATG.C2438 ATG.C2430 G2436 G2444
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVIteration ATG.BinaryPVCompare ATG.BinaryPVProof ATG.NativeSharpCode2428
open ATG.PaperII.FormedConcat2445 ATG.PaperII.FormedLiteral2445
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def lookupLift {n}(lookup:Code (n+1)):Code (n+3) :=
 .compose (.app lookup (Fin.cases (.var 0) (fun i=>.var i.succ.succ.succ)))

theorem lookupLift_exact {n}(lookup:Code (n+1))(x:Args n)(v j i:Nat):
 evalCode (lookupLift lookup) (push i (stepArgs v j x))=evalCode lookup (push i x) := by
 change evalCode lookup _=_
 congr 1
 funext k
 cases k using Fin.cases <;>rfl

def liftStep {n}(lookup:Code (n+1))(count frame cap selected:Term n):Code (n+2) :=
 let c:=liftTerm (liftTerm count)
 let s:=liftTerm (liftTerm selected)
 let p:Term (n+2):=.var 1
 let idx:=subTerm (subTerm c one) p
 let F:Term (n+2):=.app lookup (Fin.cases idx (fun i=>.var i.succ.succ))
 let suffix:=familyTerm (lookupLift lookup) c (prefixTerm (liftTerm (liftTerm frame)) p) (liftTerm (liftTerm cap))
 let name:=maxTerm (widthTerm F) (widthTerm suffix)
 let out:=injectTerm (.var 0) name (chooseT (eqT idx s) z one) (liftTerm (liftTerm cap))
 .compose (chooseT (ltT p c) (chooseT (ltT s idx) (.var 0) out) (.var 0))

theorem liftStage_exact {n}(lookup:Code (n+1))(count frame cap selected witness:Term n)
 (x:Args n)(fs:List CNF)(sel:Nat)(w:Word)
 (hc:evalTerm count x=fs.length)
 (hframe:fs.length≤(evalTerm frame x).size)
 (hcap:∀ j,(rawBody (familySuffix fs j)).length≤(evalTerm cap x).size)
 (hname:Selector.budget fs≤(evalTerm cap x).size)
 (hsel:evalTerm selected x=sel)
 (hw:evalTerm witness x=markNum w)
 (hl:∀ i (hi:i<fs.length),evalCode lookup (push i x)=markNum (rawBody fs[i])):
 ∀ j,stage (.compose witness) (liftStep lookup count frame cap selected) x j=
 markNum (liftSuffix fs sel w j) := by
 intro j
 induction j with
 | zero=>rw [liftSuffix_zero];exact hw
 | succ j ih=>
   let prev:=stage (.compose witness) (liftStep lookup count frame cap selected) x j
   let args:=stepArgs prev j x
   let c:=liftTerm (liftTerm count)
   let s:=liftTerm (liftTerm selected)
   let p:Term (n+2):=.var 1
   let idx:=subTerm (subTerm c one) p
   let F:Term (n+2):=.app lookup (Fin.cases idx (fun i=>.var i.succ.succ))
   let frame':=liftTerm (liftTerm frame)
   let cap':=liftTerm (liftTerm cap)
   let suffix:=familyTerm (lookupLift lookup) c (prefixTerm frame' p) cap'
   let name:=maxTerm (widthTerm F) (widthTerm suffix)
   let out:=injectTerm (.var 0) name (chooseT (eqT idx s) z one) cap'
   have hc':evalTerm c args=fs.length:=by change evalTerm (liftTerm (liftTerm count)) (push prev (push j x))=_;rw [lift_exact,lift_exact,hc]
   have hs':evalTerm s args=sel:=by change evalTerm (liftTerm (liftTerm selected)) (push prev (push j x))=_;rw [lift_exact,lift_exact,hsel]
   have hfr':evalTerm frame' args=evalTerm frame x:=by change evalTerm (liftTerm (liftTerm frame)) (push prev (push j x))=_;rw [lift_exact,lift_exact]
   have hca':evalTerm cap' args=evalTerm cap x:=by change evalTerm (liftTerm (liftTerm cap)) (push prev (push j x))=_;rw [lift_exact,lift_exact]
   have hi':evalTerm idx args=fs.length-1-j:=by rw [subTerm_exact,subTerm_exact,hc'];rfl
   change evalTerm (chooseT (ltT p c) (chooseT (ltT s idx) (.var 0) out) (.var 0)) args=_
   rw [chooseTerm_exact,lt_exact,hc']
   change (if boolNum (j<fs.length)=0 then prev else evalTerm (chooseT (ltT s idx) (.var 0) out) args)=_
   by_cases h:j<fs.length
   · rw [(boolNum_true _).mpr h,if_neg (by decide),chooseTerm_exact,lt_exact,hs',hi',liftSuffix_next _ _ _ _ h]
     have hd:fs.length-1-j<fs.length:=by omega
     by_cases hh:fs.length-1-j≤sel
     · rw [(boolNum_false _).mpr (by omega),if_pos rfl,if_pos hh]
       have hF:evalTerm F args=markNum (rawBody fs[fs.length-1-j]):=by
         change evalCode lookup _=_
         have he:(fun k=>evalTerm (Fin.cases idx (fun i=>.var i.succ.succ) k) args)=push (fs.length-1-j) x:=by
           funext k;cases k using Fin.cases <;>first|exact hi'|rfl
         rw [he,hl _ hd]
       have hclock:(evalTerm (prefixTerm frame' p) args).size=j:=by
         rw [prefixTerm_exact,G2428.size_bits,ATG.AdviceNative2431.prefix_paid_length]
         · rfl
         · rw [←G2428.size_bits,hfr'];exact Nat.le_trans h.le hframe
       have hS:evalTerm suffix args=markNum (rawBody (familySuffix fs j)):=by
         rw [familyTerm_prefix_exact _ _ _ _ _ fs hc' (fun i hi=>by rw [lookupLift_exact,hl _ hi]) (fun i=>by rw [hca'];exact hcap i),hclock]
       have hN:evalTerm name args=Selector.idx fs[fs.length-1-j] (familySuffix fs j):=by
         rw [maxTerm_exact,widthTerm_exact _ _ _ hF,widthTerm_exact _ _ _ hS];rfl
       have hNb:evalTerm name args≤(evalTerm cap' args).size:=by
         rw [hN,hca']
         have hv:=RawParser.formulaWidth_bound fs[fs.length-1-j]
         have h1:(encodeCNF fs[fs.length-1-j]).length≤Selector.budget fs:=by
           rw [budget_eq_sum]
           exact List.le_sum_of_mem (List.mem_map.mpr ⟨_,List.getElem_mem _,rfl⟩)
         have h2:=Selector.family_width (fs.drop (fs.length-j))
         have h3:=budget_drop_le fs (fs.length-j)
         unfold Selector.idx familySuffix
         omega
       have hbit:decide (evalTerm (chooseT (eqT idx s) z one) args≠0)=decide (fs.length-1-j≠sel):=by
         rw [chooseTerm_exact,eqT_value,hi',hs']
         by_cases he:fs.length-1-j=sel
         · simp [he];rfl
         · simp [he,show evalTerm (one:Term (n+2)) args=1 by rfl]
       have ha:evalTerm (.var 0 :Term (n+2)) args=markNum (liftSuffix fs sel w j):=ih
       change evalTerm (injectTerm (.var 0) name (chooseT (eqT idx s) z one) cap') args=_
       rw [injectTerm_exact _ _ _ _ _ _ ha hNb,hN,hbit]
     · rw [(boolNum_true _).mpr (by omega),if_neg (by decide),if_neg hh]
       exact ih
   · rw [(boolNum_false _).mpr h,if_pos rfl,liftSuffix_stable _ _ _ _ (by omega)]
     exact ih

#print axioms liftStage_exact
end
end ATG.PaperII.RawGuard2461
