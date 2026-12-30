import PrefixFamily2469
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII

/-- Suffix of roster already processed by reverse traversal. The
current witness is unchanged until its selected row is reached. -/
def liftSuffix (fs:List CNF)(sel:Nat)(w:Word)(j:Nat):Word :=
 if sel<fs.length-j then w
 else Selector.familyInject (fs.drop (fs.length-j)) (sel-(fs.length-j)) w

theorem liftSuffix_zero (fs:List CNF)(sel:Nat)(w:Word):liftSuffix fs sel w 0=w := by
 simp [liftSuffix,Selector.familyInject]

theorem liftSuffix_done (fs:List CNF)(sel:Nat)(w:Word)(j:Nat)(h:fs.length≤j):
 liftSuffix fs sel w j=Selector.familyInject fs sel w := by
 simp [liftSuffix,Nat.sub_eq_zero_of_le h]

theorem liftSuffix_next (fs:List CNF)(sel j:Nat)(w:Word)(h:j<fs.length):
 liftSuffix fs sel w (j+1)=
 if fs.length-1-j≤sel then
  Selector.inject (liftSuffix fs sel w j)
    (Selector.idx fs[fs.length-1-j] (familySuffix fs j))
    (decide (fs.length-1-j≠sel))
 else liftSuffix fs sel w j := by
 let i:=fs.length-1-j
 have hi:i<fs.length:=by omega
 have he:fs.length-(j+1)=i:=by omega
 have hp:fs.length-j=i+1:=by omega
 unfold liftSuffix familySuffix
 rw [he,hp]
 by_cases hsel:i≤sel
 · rw [if_neg (by omega),if_pos hsel,List.drop_eq_getElem_cons hi]
   by_cases hh:i=sel
   · have e:sel-i=0:=by omega
     rw [e,Selector.familyInject,if_pos (by omega)]
     change Selector.inject w _ false=Selector.inject w _ (decide (i≠sel))
     simp [hh,show fs.length-1-j=sel from hh] <;>rfl
   · have hs:0<sel-i:=by omega
     rw [show sel-i=(sel-(i+1))+1 by omega,Selector.familyInject,if_neg (by omega)]
     simp [hh,show fs.length-1-j≠sel from hh] <;>rfl
 · rw [if_pos (by omega),if_neg hsel,if_pos (by omega)]

theorem liftSuffix_stable (fs:List CNF)(sel j:Nat)(w:Word)(h:fs.length≤j):
 liftSuffix fs sel w (j+1)=liftSuffix fs sel w j := by
 rw [liftSuffix_done _ _ _ _ h,liftSuffix_done _ _ _ _ (by omega)]

theorem inject_length_any (w:Word)(N:Nat)(b:Bool):
 (Selector.inject w N b).length=max w.length N+1 := by
 simp [Selector.inject];omega

theorem liftSuffix_length (fs:List CNF)(sel j:Nat)(w:Word):
 (liftSuffix fs sel w j).length≤max w.length (Selector.budget fs)+min j fs.length := by
 induction j with
 | zero=>rw [liftSuffix_zero];simp
 | succ j ih=>
   by_cases h:j<fs.length
   · rw [liftSuffix_next _ _ _ _ h,Nat.min_eq_left (by omega)]
     have ih':(liftSuffix fs sel w j).length≤max w.length (Selector.budget fs)+j :=
       by simpa [Nat.min_eq_left h.le] using ih
     split
     · rw [inject_length_any]
       have hidx:Selector.idx fs[fs.length-1-j] (familySuffix fs j)≤Selector.budget fs := by
         have hv:=RawParser.formulaWidth_bound fs[fs.length-1-j]
         have h1:(encodeCNF fs[fs.length-1-j]).length≤Selector.budget fs:=by
           rw [budget_eq_sum]
           exact List.le_sum_of_mem (List.mem_map.mpr ⟨_,List.getElem_mem _,rfl⟩)
         have h2:=Selector.family_width (fs.drop (fs.length-j))
         have h3:=budget_drop_le fs (fs.length-j)
         unfold Selector.idx familySuffix
         omega
       omega
     · omega
   · rw [liftSuffix_stable _ _ _ _ (by omega),Nat.min_eq_right (by omega : fs.length≤j+1)]
     simpa [Nat.min_eq_right (by omega : fs.length≤j)] using ih

#print axioms liftSuffix_next
#print axioms liftSuffix_length
end ATG.PaperII.RawGuard2461
