import SharedSelect2634
namespace D2634

def flattenRows : Rows→List Nat
  | []=>[]
  | (a,b)::rs=>a::b::flattenRows rs

theorem flatten_length (rs:Rows):(flattenRows rs).length=2*rs.length:=by
  induction rs with
  | nil=>rfl
  | cons a rs ih=>cases a;simp [flattenRows,ih];omega

theorem flatten_pair (rs:Rows)(j:Nat)(h:j<rs.length):
    (flattenRows rs)[2*j]?=some rs[j].1 ∧
    (flattenRows rs)[2*j+1]?=some rs[j].2:=by
  induction rs generalizing j with
  | nil=>simp at h
  | cons ab rs ih=>
    cases ab with
    | mk a b=>
      cases j with
      | zero=>exact ⟨rfl,rfl⟩
      | succ j=>
        have h0:j<rs.length:=by simpa using h
        have he:=ih j h0
        rw [show 2*(j+1)=2*j+2 by omega,show 2*j+2+1=2*j+1+2 by omega]
        simpa [flattenRows,List.getElem?_cons_succ] using he

def pack (B:Nat):List Nat→Nat
  | []=>0
  | a::as=>a+B*pack B as
def digit (B c j:Nat):Nat:=(c/B^j)%B

theorem pack_digit {B:Nat}{xs:List Nat}{j a:Nat}(h:xs[j]?=some a)
    (H:∀ x∈xs,x<B):digit B (pack B xs) j=a:=by
  induction xs generalizing j with
  | nil=>simp at h
  | cons x xs ih=>
    have hx:=H x (by simp)
    cases j with
    | zero=>
      simp at h;subst a
      simp [pack,digit,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
    | succ j=>
      unfold digit
      rw [pack,Nat.pow_succ,Nat.mul_comm (B^j) B,←Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hx,Nat.zero_add]
      exact ih (by simpa using h) (fun y hy=>H y (by simp [hy]))

theorem pack_bound {B:Nat}{xs:List Nat}(hb:0<B)(H:∀ x∈xs,x<B):pack B xs<B^xs.length:=by
  induction xs with
  | nil=>simp [pack]
  | cons x xs ih=>
    have hx:=H x (by simp)
    have hh:=ih (fun y hy=>H y (by simp [hy]))
    have hh1:B*(pack B xs+1)≤B*B^xs.length:=Nat.mul_le_mul_left _ (by omega)
    simp only [Nat.mul_add,Nat.mul_one] at hh1
    simp only [pack,List.length_cons,Nat.pow_succ]
    rw [Nat.mul_comm (B^xs.length) B]
    omega

def packed (w:Nat)(rs:Rows):Nat:=pack (2^w) (flattenRows rs)
def wireIndex (w c j:Nat):Nat:=(c/2^(w*j))%2^w

-- This is the actual numeric D2626 field layout. All code bits fit
-- 2*G*w and both parent lookups recover exactly the supplied row.
theorem packed_fields (w:Nat)(rs:Rows)(H:∀ a∈flattenRows rs,a<2^w):
    packed w rs < 2^(w*(2*rs.length)) ∧
    ∀ j (hj:j<rs.length),
      wireIndex w (packed w rs) (2*j)=rs[j].1 ∧
      wireIndex w (packed w rs) (2*j+1)=rs[j].2:=by
  constructor
  · rw [Nat.pow_mul,←flatten_length];exact pack_bound (Nat.two_pow_pos _) H
  · intro j hj
    obtain ⟨a,b⟩:=flatten_pair rs j hj
    unfold wireIndex packed
    constructor
    · simpa only [digit,←Nat.pow_mul] using (pack_digit a H)
    · simpa only [digit,←Nat.pow_mul] using (pack_digit b H)

#print axioms flatten_pair
#print axioms packed_fields
end D2634
