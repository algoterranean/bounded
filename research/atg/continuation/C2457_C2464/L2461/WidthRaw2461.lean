import DisjRaw2461
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII
def strokeUpdate (st:Nat×Nat) (t:Word):Nat×Nat :=
 if t=tokenStroke then (max st.1 (st.2+1),st.2+1) else (st.1,0)
def strokeScan (st:Nat×Nat) (ts:List Word):Nat×Nat:=ts.foldl strokeUpdate st

theorem scan_append (st:Nat×Nat) (a b:List Word) :
 strokeScan st (a++b)=strokeScan (strokeScan st a) b := by simp [strokeScan,List.foldl_append]
theorem scan_strokes (k a b:Nat) (hab:b≤a):
 strokeScan (a,b) (List.replicate k tokenStroke)=(max a (b+k),b+k) := by
 induction k generalizing a b with
 | zero=>simp [strokeScan]; omega
 | succ k ih=>
   rw [List.replicate_succ,strokeScan,List.foldl_cons]
   change strokeScan (max a (b+1),b+1) _=_
   rw [ih _ _ (Nat.le_max_right _ _)]
   congr 1 <;>omega

theorem scan_literal (l:Literal) (a b:Nat):
 strokeScan (a,b) (litTokens l)=(max a (l.zeroBasedName+1),0) := by
 unfold litTokens
 rw [scan_append,scan_append]
 have h0:strokeScan (a,b) [if l.positive then tokenPos else tokenNeg]=(a,0):=by
   cases h:l.positive <;>simp [strokeScan,strokeUpdate,h,tokenPos,tokenNeg,tokenStroke]
 rw [h0,scan_strokes _ _ _ (Nat.zero_le _)]
 simp [strokeScan,strokeUpdate,tokenEnd,tokenStroke]
theorem scan_clauseInterior (c:List Literal) (a b:Nat):
 (strokeScan (a,b) ((c.map litTokens).flatten)).1=
 c.foldl (fun m l=>max m (l.zeroBasedName+1)) a := by
 induction c generalizing a b with
 | nil=>rfl
 | cons l c ih=>
   simp only [List.map_cons,List.flatten_cons]
   rw [scan_append,scan_literal,ih]
   rfl

theorem max_fold_init {α} (L:List α) (g:α→Nat) (a:Nat):
 L.foldl (fun m l=>max m (g l)) a = max a (L.foldl (fun m l=>max m (g l)) 0) := by
 induction L generalizing a with
 | nil=>simp
 | cons l L ih=>
   simp only [List.foldl_cons,Nat.zero_max]
   rw [ih (max a (g l)),ih (g l)]
   omega

theorem scan_clause (c:List Literal) (a b:Nat):
 strokeScan (a,b) (clauseTokens c)=(max a (clauseWidth c),0) := by
 unfold clauseTokens
 rw [scan_append,scan_append]
 change strokeScan (strokeScan (a,0) ((c.map litTokens).flatten)) [tokenClose]=_
 simp only [strokeScan, List.foldl_cons,List.foldl_nil,strokeUpdate]
 have h:tokenClose≠tokenStroke:=by decide
 rw [if_neg h]
 change ((strokeScan (a,0) ((c.map litTokens).flatten)).1,0)=_
 rw [scan_clauseInterior,max_fold_init]
 rfl

theorem scan_formula (f:CNF) (a b:Nat):
 (strokeScan (a,b) (tokens f)).1=
 f.foldl (fun m c=>max m (clauseWidth c)) a := by
 induction f generalizing a b with
 | nil=>rfl
 | cons c f ih=>
   change (strokeScan (a,b) (clauseTokens c++tokens f)).1=_
   rw [scan_append,scan_clause,ih]
   rfl

theorem actual_width_scan (f:CNF):(strokeScan (0,0) (tokens f)).1=formulaWidth f :=
 scan_formula f 0 0
#print axioms actual_width_scan
end ATG.PaperII.RawGuard2461
