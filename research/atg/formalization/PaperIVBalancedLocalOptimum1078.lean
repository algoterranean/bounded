import PaperIVBalancedFresh1078

/-! Complete literal normalization-tail rows, with actual fixed-output
equalities. An arbitrary supplied neighbour/cost program remains the
only semantic compiler interface, exposed as explicit wiring equalities. -/
namespace ATG.PaperIVBalanced1078
open PaperIVBalanced1077 SparsePLSPoint

def normalizationTail {α : Type*} (t : α) (init : α×α) (bs : List (CompareBlock α))
    (ms : List (MuxBlock α)) : List (GateEquation α) :=
  compareRows t init bs ++ ms.flatMap (fun b=>muxBlockRows t b ++ [.fixed b.out b.b])

theorem normalizationTail_length {α : Type*} (t : α) (init : α×α)
    (bs : List (CompareBlock α)) (ms : List (MuxBlock α)) :
    (normalizationTail t init bs ms).length=2+9*bs.length+5*ms.length := by
  have h (xs : List (MuxBlock α)) :
      (xs.flatMap (fun b=>muxBlockRows t b ++ [.fixed b.out b.b])).length=5*xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      simp only [List.flatMap_cons,List.length_append,muxBlockRows_length,List.length_cons,
        List.length_nil,ih]
      omega
  simp [normalizationTail,compareRows_length,h]

theorem normalizationTail_compare {α : Type*} (x : α→Bool) (t : α) (init : α×α)
    (bs : List (CompareBlock α)) (ms : List (MuxBlock α)) (ht : x t=true)
    (h : satisfiesRows x (normalizationTail t init bs ms)) :
    x (compareOut init bs).1 =
      decide (unsignedValue (bs.map (fun b=>x b.a)) < unsignedValue (bs.map (fun b=>x b.b))) := by
  apply compareRows_unsigned x t init bs ht
  intro r hr
  exact h r (List.mem_append_left _ hr)

theorem normalizationTail_fixed {α : Type*} (x : α→Bool) (t : α)
    (init : α×α) (bs : List (CompareBlock α)) (ms : List (MuxBlock α))
    (ht : x t=true) (h : satisfiesRows x (normalizationTail t init bs ms))
    (M : MuxBlock α) (hm : M∈ms) (hc : M.select=(compareOut init bs).1) :
    mux (x (compareOut init bs).1) (x M.a) (x M.b)=x M.b := by
  have hr : ∀ r∈muxBlockRows t M ++ [.fixed M.out M.b],
      r∈normalizationTail t init bs ms := by
    intro r hr
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨M,hm,hr⟩)
  have hblock : satisfiesRows x (muxBlockRows t M) :=
    fun r hm=>h r (hr r (List.mem_append_left _ hm))
  have hfix := h (.fixed M.out M.b) (hr _ (by simp))
  change x M.out=x M.b at hfix
  have hmux := muxBlockRows_exact x t M ht hblock
  rw [hc] at hmux
  exact hmux.symm.trans hfix

/-- The source program supplying candidate and cost bits is an explicit
interface; this theorem checks the whole normalization tail, rather than
assuming that all returned fixed points are local optima. -/
theorem normalizationTail_local_optimum {α : Type*} {n : Nat}
    (N : (Fin n→Bool)→Fin n→Bool) (C : (Fin n→Bool)→List Bool) (w : Nat)
    (hw : ∀ s,(C s).length=w) (s : Fin n→Bool)
    (x : α→Bool) (t : α) (init : α×α) (bs : List (CompareBlock α))
    (M : Fin n→MuxBlock α)
    (ht : x t=true)
    (hrows : satisfiesRows x (normalizationTail t init bs (List.ofFn M)))
    (hcostN : bs.map (fun b=>x b.a)=C (N s))
    (hcost : bs.map (fun b=>x b.b)=C s)
    (hsel : ∀ i,(M i).select=(compareOut init bs).1)
    (ha : ∀ i,x (M i).a=N s i) (hb : ∀ i,x (M i).b=s i) :
    unsignedValue (C s)≤unsignedValue (C (N s)) := by
  apply (normalizedWord_fixed_iff N C w hw s).mp
  funext i
  have hcomp := normalizationTail_compare x t init bs (List.ofFn M) ht hrows
  rw [hcostN,hcost] at hcomp
  have hmem : M i∈List.ofFn M := by simp
  have hfix:=normalizationTail_fixed x t init bs (List.ofFn M) ht hrows (M i) hmem (hsel i)
  rw [hcomp,ha i,hb i] at hfix
  change mux (compareWord (C (N s)) (C s)).1 (N s i) (s i)=s i
  rw [compare_exact _ _ (by rw [hw,hw])]
  exact hfix

end ATG.PaperIVBalanced1078
