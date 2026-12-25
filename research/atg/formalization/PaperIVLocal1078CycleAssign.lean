import PaperIVLocal1078Orbits

/-! Turn an actual injective parent cycle into consistent coordinates indexed
by original vertices. No duplicate vertex can acquire conflicting values. -/
namespace ATG.PaperIVLocal1078
open ATG.PaperIVLocal1077
open ATG.BilinearPath (Line)
open Function
variable {F E K V : Type*} [Field F] [Field E] [Field K]

def defaultLine : Line K := ⟨1,0,Or.inl one_ne_zero⟩
def coord (vs : List (Line K)) (i : Nat) : Line K := (vs[i]?).getD defaultLine

theorem path_row_index (ms : List (Mat K)) (vs : List (Line K))
    (h : PathData ms vs) (hl : vs.length=ms.length+1)
    (i : Nat) (hi : i<ms.length) :
    row ms[i] (coord vs i) (coord vs (i+1)) := by
  induction ms generalizing vs i with
  | nil => simp at hi
  | cons m ms ih =>
    cases vs with
    | nil => simp at hl
    | cons x vs =>
      cases vs with
      | nil => simp at hl
      | cons y vs =>
        change row m x y ∧ PathData ms (y::vs) at h
        cases i with
        | zero => exact h.1
        | succ i =>
          have hi' : i<ms.length := by simp at hi; omega
          have hl' : (y::vs).length=ms.length+1 := by simp at hl ⊢; omega
          exact ih (y::vs) h.2 hl' i hi'

theorem map_transpose (f : F→+*E) (m : Mat F) :
    mapMat f (transpose m)=transpose (mapMat f m) := by rfl

theorem assign_simple_cycle [Fintype F] [Fintype E] [Algebra F E]
    (hc : Fintype.card E=Fintype.card F^2)
    (p : V→V) (m : V→Mat F)
    (n : Nat) (hn : 0<n) (xs : Nat→V)
    (hnext : ∀ i<n, p (xs i)=xs (i+1)) (hclose : xs n=xs 0)
    (hinj : ∀ i j, i<n → j<n → xs i=xs j → i=j) :
    ∃ a : V→Line E, ∀ i<n, row (mapMat (algebraMap F E) (m (xs i)))
      (a (p (xs i))) (a (xs i)) := by
  classical
  let f := algebraMap F E
  let ms : List (Mat F) := List.ofFn (fun i : Fin n => transpose (m (xs i.val)))
  obtain ⟨vs,hclosed,hlen,hdata⟩ := cycle_array hc ms
  have hlen' : vs.length=n+1 := by simpa [ms] using hlen
  let index : Fin n → V := fun i => xs i.val
  have hindex : Injective index := fun i j he => Fin.ext (hinj i.val j.val i.isLt j.isLt he)
  letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let a : V→Line E := fun v => coord vs (invFun index v).val
  have ha : ∀ i (hi : i<n), a (xs i)=coord vs i := by
    intro i hi
    change coord vs (invFun index (index ⟨i,hi⟩)).val=coord vs i
    rw [leftInverse_invFun hindex ⟨i,hi⟩]
  have ha' : a (xs n)=coord vs n := by
    rw [hclose,ha 0 hn]
    unfold coord
    rw [List.head?_eq_getElem?,List.getLast?_eq_getElem?] at hclosed
    simpa [hlen'] using congrArg (fun s : Option (Line E) => s.getD defaultLine) hclosed
  refine ⟨a,?_⟩
  intro i hi
  have hrow := path_row_index (ms.map (mapMat f)) vs hdata (by simp; exact hlen) i
    (by simpa [ms] using hi)
  have hib : i<(ms.map (mapMat f)).length := by simpa [ms] using hi
  have hirow : (ms.map (mapMat f))[i]'hib = transpose (mapMat f (m (xs i))) := by
    simp [ms,map_transpose]
  rw [hirow] at hrow
  rw [hnext i hi,ha i hi]
  have hs : a (xs (i+1))=coord vs (i+1) := by
    by_cases hi' : i+1<n
    · exact ha _ hi'
    · have hh : i+1=n := by omega
      rw [hh]
      exact ha'
  rw [hs]
  exact (row_transpose _ _ _).mp hrow

#print axioms path_row_index
#print axioms map_transpose
#print axioms assign_simple_cycle
end ATG.PaperIVLocal1078
