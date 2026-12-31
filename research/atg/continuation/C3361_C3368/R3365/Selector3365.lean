import Std
namespace Selector3365

-- Finite counting kernel: successful timely positive receipts are
-- successful inversions after actual witness extraction.
def count {α:Type} (p:α→Bool) : List α→Nat
  | []=>0
  | x::xs=>(if p x then 1 else 0)+count p xs

theorem count_mono {α:Type}(p q:α→Bool)(xs:List α)
    (h:∀x,p x=true→q x=true):count p xs≤count q xs:=by
  induction xs with
  | nil=>simp [count]
  | cons x xs ih=>
    by_cases hp:p x=true
    · simp [count,hp,h x hp,ih]
    · simp [count,hp]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem count_complement {α:Type}(p:α→Bool)(xs:List α):
    count p xs+count (fun x=> !(p x)) xs=xs.length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    cases hx:p x <;> simp [count,hx] <;> omega

theorem count_union {α:Type}(p q:α→Bool)(xs:List α):
    count (fun x=>p x || q x) xs≤count p xs+count q xs:=by
  induction xs with
  | nil=>simp [count]
  | cons x xs ih=>
    cases hp:p x <;> cases hq:q x <;> simp [count,hp,hq] <;> omega

theorem hard_abundant {α:Type}(timely inversion:α→Bool)(xs:List α)
    (h:∀x,timely x=true→inversion x=true)
    (hhalf:2*count inversion xs≤xs.length):
    xs.length≤2*count (fun x=> !(timely x)) xs:=by
  have hm:=count_mono timely inversion xs h
  have hc:=count_complement timely xs
  omega

-- A finite hit is validated before output. No uniform HSG existence
-- is asserted by this finite kernel.
def select {α:Type}(p:α→Bool):List α→Option α
  | []=>none
  | x::xs=>if p x then some x else select p xs

theorem select_hit {α:Type}(p:α→Bool)(xs:List α)
    (h:∃x,x∈xs∧p x=true):
    ∃x,select p xs=some x∧p x=true:=by
  induction xs with
  | nil=>simp at h
  | cons x xs ih=>
    by_cases hp:p x=true
    · exact ⟨x,by simp [select,hp],hp⟩
    · have ht:∃y,y∈xs∧p y=true:=by
        obtain ⟨y,hy,hy'⟩:=h
        rcases List.mem_cons.mp hy with hxy|hy
        · subst y;exact False.elim (hp hy')
        · exact ⟨y,hy,hy'⟩
      obtain ⟨y,hy,hs⟩:=ih ht
      exact ⟨y,by simp [select,hp,hy],hs⟩

-- Exact sparse-menu surgery: success on any nonmenu modified image
-- transfers to the tagged old inverter. This kernel is independent of
-- the asymptotic cryptographic negligible-density argument.
def tagged {α β:Type}(p:α→Bool)(f:α→β)(x:α):Sum α β:=
  if p x then .inl x else .inr (f x)

theorem outside_menu {α β:Type}(p:α→Bool)(f:α→β)(x z:α)
    (hx:p x=false)(h:tagged p f z=tagged p f x):
    f z=f x:=by
  by_cases hz:p z=true
  · simp [tagged,hx,hz] at h
  · have hz':p z=false:=by cases he:p z <;> simp_all
    simpa [tagged,hx,hz'] using h

theorem sparse_loss {α:Type}(menu newSucc oldSucc:α→Bool)(xs:List α)
    (h:∀x,menu x=false→newSucc x=true→oldSucc x=true):
    count newSucc xs≤count menu xs+count oldSucc xs:=by
  have hm:∀x,newSucc x=true→(menu x || oldSucc x)=true:=by
    intro x hx
    cases hp:menu x
    · simp [h x hp hx]
    · simp
  exact Nat.le_trans (count_mono _ _ _ hm) (count_union _ _ _)

-- Short seed m=C ceil(log2(a+2)) permits exhaustive search polynomial
-- in the cutoff. The next bound charges an entire padded cutoff.
theorem enumeration_poly (a L C:Nat)(h:2^L≤2*(a+2)):
    2^(C*L)≤(a+2)^(2*C):=by
  rw [Nat.mul_comm C L,Nat.pow_mul,Nat.pow_mul]
  apply Nat.pow_le_pow_left _ C
  exact Nat.le_trans h (by rw [Nat.pow_succ,Nat.pow_one]; exact Nat.mul_le_mul_right (a+2) (by omega))

theorem padded_security (L C k D s:Nat)(h:s*(k*D)≤C):
    (2^(k*L))^(D*s)≤2^(C*L):=by
  rw [←Nat.pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  have hx:=Nat.mul_le_mul_right L h
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hx

#print axioms count_mono
#print axioms count_complement
#print axioms count_union
#print axioms hard_abundant
#print axioms select_hit
#print axioms outside_menu
#print axioms sparse_loss
#print axioms enumeration_poly
#print axioms padded_security
end Selector3365
