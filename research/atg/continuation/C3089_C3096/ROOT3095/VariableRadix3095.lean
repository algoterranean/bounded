import PaperII
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
namespace Root3095
open ATG.PaperII

def value (p:Nat) : List Nat → Nat
| [] => 0
| a::as => a+p*value p as

/-- Exact physical digit relation with one carry per digit. No finite prime
    menu is embedded in the statement. -/
inductive Carries (p:Nat) : List Nat → List Nat → Nat → Nat → Prop
| nil (c:Nat) : Carries p [] [] c c
| cons {a b cin d cout:Nat} {as bs:List Nat}
    (h:a+b+cin=p*d) (tail:Carries p as bs d cout) : Carries p (a::as) (b::bs) cin cout

theorem carry_exact {p:Nat} {as bs:List Nat} {cin cout:Nat}
    (h:Carries p as bs cin cout): value p as+value p bs+cin = p^as.length*cout := by
  induction h with
  | nil c => simp [value]
  | @cons a b cin d cout as bs h tail ih =>
    simp only [value,List.length_cons,pow_succ]
    calc
      a+p*value p as+(b+p*value p bs)+cin = (a+b+cin)+p*(value p as+value p bs) := by ring
      _ = p*(value p as+value p bs+d) := by rw [h]; ring
      _ = p^as.length*p*cout := by rw [ih]; ring

theorem carry_modular {p:Nat} {as bs:List Nat} {cout:Nat}
    (h:Carries p as bs 0 cout): p^as.length ∣ value p as+value p bs := by
  exact ⟨cout,by simpa using carry_exact h⟩

/-- The literal low radix digits being zero gives retained local precision. -/
theorem zero_prefix (p q:Nat) (bs:List Nat):
    value p (List.replicate q 0 ++ bs)=p^q*value p bs := by
  induction q with
  | zero => simp
  | succ q ih => simp [List.replicate_succ,value,ih,pow_succ]; ring

theorem error_precision (p q:Nat) (bs:List Nat):
    p^q∣value p (List.replicate q 0++bs) := ⟨value p bs,zero_prefix p q bs⟩

/-- Given the actual checked modular power residue and zero error prefix,
    the retained divisibility applies to the original exact power, even if
    the latter is never physically expanded. -/
theorem lift_retained_precision {p q Y x e t Q:Nat}
    (hq:q≤Q) (hx:x=Y^t % p^Q) (hd:p^Q∣x+e) : p^q∣Y^t+e := by
  have hqq : p^q∣p^Q := ⟨p^(Q-q),by rw [←pow_add,Nat.add_sub_of_le hq]⟩
  have hx' : p^q∣x+e := hqq.trans hd
  have hmul : p^q∣p^Q*(Y^t/p^Q) := hqq.trans (dvd_mul_right _ _)
  have heq : Y^t+e=x+e+p^Q*(Y^t/p^Q) := by
    rw [hx]; have h := Nat.mod_add_div (Y^t) (p^Q); omega
  rw [heq]; exact dvd_add hx' hmul

/-- Variable local prime and descriptor guards have no influence on the
    number of successful indices once an explicit uniform threshold is known. -/
theorem actual_count {W:Type}(V:W→W→Bool)(h:Nat→Nat→W)(g:Nat→W)(S:Nat→Prop)
    (B:Nat→Nat)(cert:∀j m,S m→V (g m) (h j m)=true→m≤B j):
    CountModulus V h g S (fun j=>some (B j+1)) := by
  intro j _
  let K:=List.range (B j+1)
  refine ⟨B j+1,rfl,K,List.nodup_range,by simp [K],?_⟩
  intro m hm hs
  exact List.mem_range.mpr (by have hh:=cert j m hm hs; omega)

#print axioms carry_exact
#print axioms carry_modular
#print axioms zero_prefix
#print axioms error_precision
#print axioms lift_retained_precision
#print axioms actual_count
end Root3095
