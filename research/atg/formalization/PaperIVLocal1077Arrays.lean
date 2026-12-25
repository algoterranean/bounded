import PaperIVLocal1077Attachments

/-! Extract an actual list of nonzero homogeneous factor representatives from
the recursive row geometry. Closing endpoints are literally identical. -/
namespace ATG.PaperIVLocal1077
open ATG.BilinearPath (Line)
variable {K : Type*} [Field K]

def PathData : List (Mat K) → List (Line K) → Prop
  | [], [_] => True
  | m::ms, x::y::ys => row m x y ∧ PathData ms (y::ys)
  | _, _ => False

theorem rows_array (ms : List (Mat K)) (x y : Line K) (h : Rows ms x y) :
    ∃ values, values.head?=some x ∧ values.getLast?=some y ∧
      values.length=ms.length+1 ∧ PathData ms values := by
  induction ms generalizing x with
  | nil =>
    have hxy : x=y := h
    exact ⟨[x],rfl,by simp [hxy],rfl,trivial⟩
  | cons m ms ih =>
    obtain ⟨z,hxz,hzy⟩ := h
    obtain ⟨vs,hhd,hlast,hlen,hdata⟩ := ih z hzy
    cases vs with
    | nil => simp at hhd
    | cons v vs =>
      have hv : v=z := by simpa using hhd
      subst v
      exact ⟨x::z::vs,rfl,by simpa using hlast,by simp at hlen ⊢; omega,⟨hxz,hdata⟩⟩

theorem cycle_array [Fintype K] {F : Type*} [Field F] [Fintype F] [Algebra F K]
    (hc : Fintype.card K=Fintype.card F^2) (ms : List (Mat F)) :
    ∃ values : List (Line K), values.head?=values.getLast? ∧
      values.length=ms.length+1 ∧ PathData (ms.map (mapMat (algebraMap F K))) values := by
  obtain ⟨x,hx⟩ := any_cycle_extension hc ms
  obtain ⟨vs,hhd,hlast,hlen,hd⟩ := rows_array _ x x hx
  exact ⟨vs,hhd.trans hlast.symm,by simpa using hlen,hd⟩

#print axioms rows_array
#print axioms cycle_array
end ATG.PaperIVLocal1077
