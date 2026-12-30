import Std
namespace RankBoundary3036

def span : List Nat→List Nat
  | []=>[0]
  | b::bs=>span bs ++ (span bs).map (fun x=>b ^^^ x)

theorem span_length (bs:List Nat): (span bs).length=2^bs.length := by
  induction bs with
  | nil=>rfl
  | cons b bs ih=>simp [span,ih,Nat.pow_succ,Nat.mul_two]

theorem span_zero (bs:List Nat):0∈span bs := by
  induction bs with
  | nil=>simp [span]
  | cons b bs ih=>simp [span,List.mem_append,ih]

theorem span_xor (bs:List Nat){x y:Nat}(hx:x∈span bs)(hy:y∈span bs):
    x ^^^ y ∈ span bs := by
  induction bs generalizing x y with
  | nil=>simp [span] at *;simp_all
  | cons b bs ih=>
    simp only [span,List.mem_append,List.mem_map] at hx hy ⊢
    rcases hx with hx|⟨a,ha,rfl⟩ <;> rcases hy with hy|⟨c,hc,rfl⟩
    · exact Or.inl (ih hx hy)
    · refine Or.inr ⟨x ^^^ c,ih hx hc,?_⟩
      rw [←Nat.xor_assoc, Nat.xor_comm b x, Nat.xor_assoc]
    · exact Or.inr ⟨a ^^^ y,ih ha hy,by rw [Nat.xor_assoc]⟩
    · apply Or.inl
      have h : (b ^^^ a) ^^^ (b ^^^ c)=a ^^^ c := by
        calc
          (b ^^^ a) ^^^ (b ^^^ c) = b ^^^ (a ^^^ (b ^^^ c)) := Nat.xor_assoc _ _ _
          _ = b ^^^ (b ^^^ (a ^^^ c)) := by rw [←Nat.xor_assoc a b c,Nat.xor_comm a b,Nat.xor_assoc b a c]
          _ = a ^^^ c := by rw [←Nat.xor_assoc b b (a ^^^ c),Nat.xor_self,Nat.zero_xor]
      rw [h];exact ih ha hc

def sumXor (xs:List Nat):Nat:=xs.foldr (· ^^^ ·) 0

theorem sum_in_span (bs xs:List Nat)(h:∀ x∈xs,x∈span bs):
    sumXor xs∈span bs := by
  induction xs with
  | nil=>exact span_zero bs
  | cons x xs ih=>
    apply span_xor bs (h x (by simp))
    exact ih (fun y hy=>h y (by simp [hy]))

theorem offset_cover (b:Nat)(bs xs:List Nat)(h:∀ x∈xs,x∈span bs):
    b ^^^ sumXor xs ∈ (span bs).map (fun y=>b ^^^ y) :=
  List.mem_map.mpr ⟨sumXor xs,sum_in_span bs xs h,rfl⟩

#print axioms span_length
#print axioms span_zero
#print axioms span_xor
#print axioms sum_in_span
#print axioms offset_cover
end RankBoundary3036
