import Std
namespace HashLift3405

def single (x : Nat) := if x=1 then 1 else 0

theorem local_moment (x : Nat) : x ≤ single x + x*(x-1) := by
  by_cases h : x=1
  · simp [h,single]
  · by_cases hz : x=0
    · simp [hz,single]
    · have hx : 1 ≤ x-1 := by omega
      have hh := Nat.mul_le_mul_left x hx
      simp only [Nat.mul_one] at hh
      simpa [single,h] using hh

theorem moment_bound (xs : List Nat) :
    xs.sum ≤ (xs.map single).sum + (xs.map (fun x => x*(x-1))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.map_cons]
    have hm := local_moment x
    omega

/-- A scaled dyadic mass <= 1 yields probability domination after
multiplication by the fixed framing penalty. -/
theorem domination (a den scale framing : Nat) (h : a*scale ≤ den) :
    a*scale*framing ≤ den*framing := Nat.mul_le_mul_right framing h

/-- Subtract the collision and erroneous-query mass from good mass. -/
theorem good_left (good collision err total : Nat)
    (hg : total*23 ≤ good*256)
    (he : err*64 ≤ total)
    (hc : collision ≤ err) :
    total*19 ≤ (good-collision)*256 := by
  omega

/-- If each of a list of bit responses agrees with one witness,
the reconstructed bit list is exactly that witness. -/
theorem bits_exact {a b : List Bool} (hlen : a.length=b.length)
    (h : ∀ i : Nat, a[i]?=b[i]?) : a=b := by
  exact List.ext_getElem? h

#print axioms local_moment
#print axioms moment_bound
#print axioms domination
#print axioms good_left
#print axioms bits_exact
end HashLift3405
