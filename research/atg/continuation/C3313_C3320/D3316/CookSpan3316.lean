import SpanCrop3308
namespace ATG.CookSpan3316
open ATG.SpanCrop3308
abbrev Vec (n:Nat) := Fin n→Bool

theorem image_sum {n m:Nat}(f:Vec n→Vec m)
    (hz:f (fun _=>false)=(fun _=>false))
    (hx:∀ v w,f (xorVec v w)=xorVec (f v) (f w)) (L:List (Vec n)):
    f (sumVec L)=sumVec (L.map f) := by
  induction L with
  | nil => exact hz
  | cons v vs ih =>
    simp only [sumVec,List.map_cons,hx,ih]

theorem closure_image {n m:Nat}(f:Vec n→Vec m)
    (hz:f (fun _=>false)=(fun _=>false))
    (hx:∀ v w,f (xorVec v w)=xorVec (f v) (f w))
    (A:List (Vec n))(B:List (Vec m))
    (hc:∀ v∈A,Span B (f v))(v:Vec n)(hv:Span A v):Span B (f v) := by
  obtain ⟨L,hl,he⟩:=hv
  rw [←he,image_sum f hz hx]
  apply span_sum
  intro w hw
  obtain ⟨u,hu,he⟩:=List.mem_map.mp hw
  rw [←he]
  exact hc u (hl u hu)

/-- Uniform padded widths allow a single state dimension throughout.
Each layer's local CNF checks a genuine supplied closure. -/
inductive CheckedRun {n:Nat} : List (Vec n)→Vec n→List (Vec n)→Vec n→Prop
  | nil (B:List (Vec n))(v:Vec n) : CheckedRun B v B v
  | cons {A B C:List (Vec n)}{v w:Vec n}
      (f:Vec n→Vec n)
      (hz:f (fun _=>false)=(fun _=>false))
      (hx:∀ x y,f (xorVec x y)=xorVec (f x) (f y))
      (hc:∀ u∈A,Span B (f u))
      (h:CheckedRun B (f v) C w) :
      CheckedRun A v C w

theorem checked_reachable {n:Nat}{A B:List (Vec n)}{u v:Vec n}
    (h:CheckedRun A u B v)(hu:Span A u):Span B v := by
  induction h with
  | nil => exact hu
  | cons f hz hx hc h ih =>
    exact ih (closure_image f hz hx _ _ hc _ hu)

theorem checked_zero {n:Nat}{A B:List (Vec n)}{u v:Vec n}
    (h:CheckedRun A u B v)(hu:Span A u)
    (g:Vec n→Bool)(hz:g (fun _=>false)=false)
    (hx:∀ x y,g (xorVec x y)=(g x ^^ g y))
    (hfin:∀ w∈B,g w=false):g v=false :=
  annihilate_span g hz hx B hfin v (checked_reachable h hu)

theorem parity_append (a b:List Bool):parity (a++b)=(parity a ^^ parity b) := by
  induction a with
  | nil => simp [parity]
  | cons x xs ih =>
    simp only [List.cons_append,parity,ih]
    cases x <;> cases parity xs <;> cases parity b <;> rfl

theorem zero_pad (a:List Bool)(m:Nat):
    parity (a++List.replicate m false)=parity a := by
  have h:parity (List.replicate m false)=false := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,parity,ih]
  simp [parity_append,h]

/-- Actual two implication clauses are precisely equality. -/
theorem equality_clauses (a b:Bool):
    ((!a || b) && (a || !b))=true ↔ a=b := by
  cases a <;> cases b <;> decide

#print axioms image_sum
#print axioms closure_image
#print axioms checked_reachable
#print axioms checked_zero
#print axioms parity_append
#print axioms zero_pad
#print axioms equality_clauses
end ATG.CookSpan3316
