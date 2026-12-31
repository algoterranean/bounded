import Std
namespace ATG.SpanCrop3308
variable {V W : Type}
def xorVec {n:Nat}(x y:Fin n→Bool):Fin n→Bool := fun i=>x i ^^ y i
def sumVec {n:Nat} : List (Fin n→Bool)→Fin n→Bool
  | [] => fun _=>false
  | a::as => xorVec a (sumVec as)
/-- Span proof consists of explicitly selected basis rows. -/
def Span {n:Nat}(B:List (Fin n→Bool))(v:Fin n→Bool):Prop :=
  ∃ L:List (Fin n→Bool), (∀ w∈L,w∈B) ∧ sumVec L=v

theorem sum_append {n:Nat}(a b:List (Fin n→Bool)) :
    sumVec (a++b)=xorVec (sumVec a) (sumVec b) := by
  induction a with
  | nil => funext i; simp [sumVec,xorVec]
  | cons x xs ih =>
    simp only [List.cons_append,sumVec,ih]
    funext i
    simp only [xorVec]
    cases x i <;> cases sumVec xs i <;> cases sumVec b i <;> rfl

theorem span_xor {n:Nat}(B:List (Fin n→Bool))(v w:Fin n→Bool)
    (hv:Span B v)(hw:Span B w):Span B (xorVec v w) := by
  obtain ⟨L,hL,eL⟩:=hv
  obtain ⟨K,hK,eK⟩:=hw
  refine ⟨L++K,?_,by rw [sum_append,eL,eK]⟩
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact hL a h
  · exact hK a h

theorem span_sum {n:Nat}(B L:List (Fin n→Bool))
    (h:∀ v∈L,Span B v):Span B (sumVec L) := by
  induction L with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons v vs ih =>
    exact span_xor B v _ (h v (by simp)) (ih (fun w hw=>h w (by simp [hw])))

theorem linear_on_sum {n:Nat}(f:(Fin n→Bool)→Bool)
    (hz:f (fun _=>false)=false)
    (hx:∀ v w,f (xorVec v w)=(f v ^^ f w))
    (L:List (Fin n→Bool))(h:∀ v∈L,f v=false) :
    f (sumVec L)=false := by
  induction L with
  | nil => exact hz
  | cons v vs ih =>
    rw [sumVec,hx,h v (by simp),ih (fun w hw=>h w (by simp [hw]))]
    rfl

theorem annihilate_span {n:Nat}(f:(Fin n→Bool)→Bool)
    (hz:f (fun _=>false)=false)
    (hx:∀ v w,f (xorVec v w)=(f v ^^ f w))
    (B:List (Fin n→Bool))(h:∀ v∈B,f v=false)(v:Fin n→Bool)
    (hv:Span B v):f v=false := by
  obtain ⟨L,hL,eL⟩:=hv
  rw [←eL]
  exact linear_on_sum f hz hx L (fun w hw=>h w (hL w hw))

def parity : List Bool→Bool
| []=>false
| b::bs=>b ^^ parity bs

theorem parity_xor_map {I:Type}(L:List I)(a b:I→Bool):
    parity (L.map fun i=>a i ^^ b i) =
    (parity (L.map a) ^^ parity (L.map b)) := by
  induction L with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons,parity,ih]
    cases a i <;> cases b i <;> cases parity (is.map a) <;> cases parity (is.map b) <;> rfl

def dotv {n:Nat}(v w:Fin n→Bool):Bool :=
  parity ((List.finRange n).map fun i=>v i && w i)

theorem dotv_xor {n:Nat}(a b c:Fin n→Bool):
    dotv (xorVec a b) c=(dotv a c ^^ dotv b c) := by
  unfold dotv
  rw [←parity_xor_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [xorVec]
  cases a i <;> cases b i <;> cases c i <;> rfl

/-- Left crop: every weighted first-step row is already in the old
next span, so the entire new initial row is in that very same span. -/
theorem left_crop {n:Nat}(B L:List (Fin n→Bool))(newInit:Fin n→Bool)
    (he:sumVec L=newInit)(h:∀ v∈L,Span B v):Span B newInit := by
  rw [←he]
  exact span_sum B L h

/-- Right crop: every contributing last-step row is already in the old
terminal annihilator, hence their sum is also annihilated. -/
theorem right_crop {n:Nat}(f:(Fin n→Bool)→Bool)
    (hz:f (fun _=>false)=false)
    (hx:∀ v w,f (xorVec v w)=(f v ^^ f w))
    (B L:List (Fin n→Bool))(h:∀ v∈B,f v=false)(hs:∀ v∈L,Span B v):
    f (sumVec L)=false :=
  annihilate_span f hz hx B h _ (span_sum B L hs)

#print axioms sum_append
#print axioms span_xor
#print axioms span_sum
#print axioms linear_on_sum
#print axioms annihilate_span
#print axioms dotv_xor
#print axioms left_crop
#print axioms right_crop
end ATG.SpanCrop3308
