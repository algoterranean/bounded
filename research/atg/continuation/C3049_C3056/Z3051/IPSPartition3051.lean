import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace ATG.IPSPartition3051

variable {R : Type} [CommRing R]

-- Actual multilinear Boolean indicators; all assignments expand the
-- product of x+(1-x), even in characteristic two.
def parts : List R → List R
  | [] => [1]
  | a::xs => (parts xs).map (fun v => a*v) ++
             (parts xs).map (fun v => (1-a)*v)

theorem map_mul_sum (a : R) (L : List R) :
    (L.map (fun v => a*v)).sum = a*L.sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp [ih,mul_add]

theorem parts_sum (xs : List R) : (parts xs).sum = 1 := by
  induction xs with
  | nil => simp [parts]
  | cons a xs ih =>
    rw [parts,List.sum_append,map_mul_sum,map_mul_sum,ih,mul_one,mul_one]
    rw [←add_sub_assoc]
    exact add_sub_cancel_left a 1

theorem selected_factor {I : Type} [DecidableEq I] (a b : Finset I)
    (h : a ⊆ b) (f : I → R) :
    ∏ i ∈ b, f i = (∏ i ∈ a, f i) * (∏ i ∈ b \ a, f i) := by
  rw [mul_comm]
  exact (Finset.prod_sdiff h).symm

-- Every partition piece can be charged to one actually false normalized
-- clause; summing genuine factors yields a Hilbert-like IPS certificate.
theorem choose_products (l : List R) (P : R → Prop)
    (h : ∀ v ∈ l, ∃ a b : R, P a ∧ v = a*b) :
    ∃ L : List (R × R), (∀ ab ∈ L, P ab.1) ∧
      (L.map fun ab => ab.1*ab.2).sum = l.sum := by
  induction l with
  | nil =>
    exact ⟨[],by simp,by simp⟩
  | cons v l ih =>
    obtain ⟨a,b,ha,hv⟩ := h v (by simp)
    obtain ⟨L,hL,he⟩ := ih (fun w hw => h w (by simp [hw]))
    refine ⟨(a,b)::L,?_,?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with hp|hp
      · simpa [hp] using ha
      · exact hL p hp
    · simp [hv,he]

theorem partition_certificate (xs : List R) (P : R → Prop)
    (h : ∀ v ∈ parts xs, ∃ a b : R, P a ∧ v = a*b) :
    ∃ L : List (R × R), (∀ ab ∈ L, P ab.1) ∧
      (L.map fun ab => ab.1*ab.2).sum = 1 := by
  obtain ⟨L,hL,he⟩ := choose_products (parts xs) P h
  exact ⟨L,hL,he.trans (parts_sum xs)⟩

theorem ips_no_common_zero {X Y : Type} [Nontrivial R]
    (C : X → (Y → R) → R) (p : X → Y → R)
    (h0 : ∀ x, C x (fun _ => 0) = 0)
    (h1 : ∀ x, C x (p x) = 1)
    (x : X) (hz : ∀ y, p x y = 0) : False := by
  have he : p x = fun _ => 0 := funext hz
  have h := h1 x
  rw [he,h0 x] at h
  exact zero_ne_one h

#print axioms parts_sum
#print axioms selected_factor
#print axioms choose_products
#print axioms partition_certificate
#print axioms ips_no_common_zero
end ATG.IPSPartition3051
