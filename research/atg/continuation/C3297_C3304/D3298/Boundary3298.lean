import Local3290
namespace D3298
open D3290
def dot {S : Type} (states:List S) (u v:S→Bool) :=
  px (states.map fun s=>u s && v s)
def rowStep {S V : Type} (states:List S) (u:S→Bool) (M:S→V→Bool) : V→Bool :=
  fun v=>dot states u (fun s=>M s v)
def colStep {S V : Type} (states:List V) (M:S→V→Bool) (v:V→Bool) : S→Bool :=
  fun s=>dot states (M s) v
theorem rowCol {S V : Type} (ss:List S) (vs:List V)
    (u:S→Bool) (M:S→V→Bool) (v:V→Bool) :
    dot vs (rowStep ss u M) v = dot ss u (colStep vs M v) := by
  simp only [dot, rowStep, colStep]
  calc
    _ = px (vs.map fun y=>px (ss.map fun x=>(u x&&M x y)&&v y)) := by
      congr 1
      apply List.map_congr_left
      intro y _
      rw [Bool.and_comm, ← px_distrib_map]
      congr 1
      apply List.map_congr_left
      intro x _
      exact Bool.and_comm _ _
    _ = px (ss.map fun x=>px (vs.map fun y=>(u x&&M x y)&&v y)) :=
      px_swap vs ss _
    _ = _ := by
      congr 1
      apply List.map_congr_left
      intro x _
      rw [← px_distrib_map]
      congr 1
      apply List.map_congr_left
      intro y _
      exact Bool.and_assoc _ _ _
theorem liveRow {S V X : Type} (ss:List S) (vs:List V) (u:S→Bool)
    (M:X→S→V→Bool) (v:V→Bool) (b:X→Bool) (w:V→Bool)
    (sep:∀ x y,rowStep ss u (M x) y = (b x&&w y)) (x:X) :
    dot vs (rowStep ss u (M x)) v = (b x&&dot vs w v) := by
  unfold dot
  rw [← px_distrib_map]
  congr 1
  apply List.map_congr_left
  intro y _
  rw [sep]
  exact Bool.and_assoc _ _ _
theorem liveColumn {S V X : Type} (ss:List S) (vs:List V) (u:S→Bool)
    (M:X→S→V→Bool) (v:V→Bool) (b:X→Bool) (w:S→Bool)
    (sep:∀ x y,colStep vs (M x) v y = (b x&&w y)) (x:X) :
    dot ss u (colStep vs (M x) v) = (b x&&dot ss u w) := by
  unfold dot
  rw [← px_distrib_map]
  congr 1
  apply List.map_congr_left
  intro y _
  rw [sep]
  cases u y <;> cases b x <;> cases w y <;> rfl
theorem pairLive (b c a d : Bool) :
    ((b&&a)&&(c&&d)) = ((b&&c)&&(a&&d)) := by
  cases b <;> cases c <;> cases a <;> cases d <;> rfl

-- Here X is the remaining output word, h the literal residual CP after
-- a chosen boundary term. Every remaining output coordinate obeys the
-- same selected dual, never a different per-word pivot.
theorem residualTensor {I J X : Type} [DecidableEq I]
    (i0:I) (pre post:List I) (js:List J) (hp:i0∉pre) (hq:i0∉post)
    (d:J→Bool) (p:I→J→Bool) (h:I→X→Bool) (anchor:J→Bool) (T:X→Bool)
    (dual:∀ i,px (js.map fun j=>d j&&p i j) = (i==i0))
    (pin:px (js.map fun j=>d j&&anchor j)=true)
    (valid:∀ j x,px ((pre++[i0]++post).map fun i=>p i j&&h i x)=(anchor j&&T x)) :
    ∀ x,h i0 x = T x := by
  intro x
  exact actual_projected_cp i0 pre post js hp hq d p (fun i=>h i x) anchor (T x) dual pin (fun j=>valid j x)

#print axioms rowCol
#print axioms liveRow
#print axioms liveColumn
#print axioms pairLive
#print axioms residualTensor
end D3298
