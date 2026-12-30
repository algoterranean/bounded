import Rank3036
namespace ANF3052
open RankBoundary3036

theorem generator_mem (bs:List Nat)(x:Nat)(h:x∈bs):x∈span bs:=by
  induction bs with
  | nil=>simp at h
  | cons b bs ih=>
    rcases List.mem_cons.mp h with rfl|h'
    · simp only [span,List.mem_append,List.mem_map]
      exact Or.inr ⟨0,span_zero bs,by simp [Nat.xor_zero]⟩
    · exact List.mem_append.mpr (Or.inl (ih h'))

theorem span_preserve (as bs:List Nat)(h:∀ x∈as,x∈span bs){v:Nat}(hv:v∈span as):
    v∈span bs := by
  induction as generalizing v with
  | nil=>simp [span] at hv;subst v;exact span_zero bs
  | cons a as ih=>
    simp only [span,List.mem_append,List.mem_map] at hv
    rcases hv with hv|⟨w,hw,rfl⟩
    · exact ih (fun x hx=>h x (by simp [hx])) hv
    · exact span_xor bs (h a (by simp)) (ih (fun x hx=>h x (by simp [hx])) hw)

theorem pair_inverse (a b:Nat):a ^^^ (a ^^^ b)=b:=by
  rw [←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]

theorem mobius_pair_span (a b:Nat)(tail:List Nat)(v:Nat):
    v∈span (a::b::tail) ↔ v∈span (a::(a ^^^ b)::tail) := by
  constructor <;> intro hv
  · apply span_preserve _ _ _ hv
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact generator_mem _ _ (by simp)
    rcases List.mem_cons.mp hx with hxb|hx
    · subst x
      have hh:=span_xor (a::(a ^^^ b)::tail) (generator_mem _ a (by simp)) (generator_mem _ (a ^^^ b) (by simp))
      rw [pair_inverse] at hh
      exact hh
    · exact generator_mem _ _ (by simp [hx])
  · apply span_preserve _ _ _ hv
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact generator_mem _ _ (by simp)
    rcases List.mem_cons.mp hx with rfl|hx
    · exact span_xor _ (generator_mem _ a (by simp)) (generator_mem _ b (by simp))
    · exact generator_mem _ _ (by simp [hx])

#print axioms generator_mem
#print axioms span_preserve
#print axioms pair_inverse
#print axioms mobius_pair_span
end ANF3052
