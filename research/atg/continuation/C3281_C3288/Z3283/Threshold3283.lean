import Std
namespace ATG.Threshold3283

def ones : List Bool→Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+ones bs

-- Coordinatewise monotone statuses, no relation between witness bytes.
def mono : List Bool→List Bool→Prop
  | [],[] => True
  | a::as,b::bs => (a=true→b=true)∧mono as bs
  | _,_ => False

theorem count_le {xs ys:List Bool}(h:mono xs ys) : ones xs≤ones ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [mono,ones]
  | cons a as ih =>
    cases ys with
    | nil => contradiction
    | cons b bs =>
      have ht:=ih h.2
      cases a <;> cases b
      · simpa [ones] using ht
      · simp [ones]; omega
      · have hf:=h.1 rfl; contradiction
      · simp [ones]; omega

theorem count_strict {xs ys:List Bool}(h:mono xs ys)(hne:xs≠ys) :
    ones xs<ones ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [mono]
  | cons a as ih =>
    cases ys with
    | nil => contradiction
    | cons b bs =>
      have ht:=count_le h.2
      cases a <;> cases b
      · have hr:=ih h.2 (fun he=>hne (by rw [he]))
        simpa [ones] using hr
      · simp [ones]; omega
      · have hf:=h.1 rfl; contradiction
      · have hr:=ih h.2 (fun he=>hne (by rw [he]))
        simp [ones];omega

theorem ones_length (xs:List Bool) : ones xs≤xs.length := by
  induction xs with
  | nil => decide
  | cons a as ih => cases a <;> simp [ones] <;> omega

theorem distinct_threshold_bound (mask:Nat→List Bool)(M t:Nat)
    (hlen:∀ b,(mask b).length≤M)
    (hmono:∀ b,b<t→mono (mask b) (mask (b+1)))
    (hneq:∀ b,b<t→mask b≠mask (b+1)) :
    t≤M := by
  have hstep:∀ b,b≤t→b≤ones (mask b) := by
    intro b hb
    induction b with
    | zero => omega
    | succ b ih =>
      have h1:=ih (by omega)
      have h2:=count_strict (hmono b (by omega)) (hneq b (by omega))
      omega
  exact Nat.le_trans (hstep t (by omega)) (Nat.le_trans (ones_length _) (hlen t))

#print axioms count_le
#print axioms count_strict
#print axioms ones_length
#print axioms distinct_threshold_bound
end ATG.Threshold3283
