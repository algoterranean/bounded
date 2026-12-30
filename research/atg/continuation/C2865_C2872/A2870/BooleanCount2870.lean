import PaperII
namespace ATG.PaperII.BooleanCount2870

/-- Nonnegative integer addition, not arbitrary mod-p equality. -/
theorem zero_children (a b : Nat) (h : a+b=0) : a=0 ∧ b=0 := by omega

theorem zero_mod_no_wrap (p a b : Nat) (hp : a+b<p)
    (h : (a+b)%p=0) : a=0 ∧ b=0 := by
  rw [Nat.mod_eq_of_lt hp] at h
  exact zero_children a b h

/-- Literal Boolean path through actual explicit prefix circuit states. -/
theorem prefix_zero (C : Word → Nat) (N : Nat)
    (hstep : ∀ w, w.length < N → C w = C (w++[false])+C (w++[true])) :
    ∀ w t, w.length+t.length≤N → C w=0 → C (w++t)=0 := by
  intro w t
  induction t generalizing w with
  | nil => simp
  | cons b bs ih =>
    intro hn hz
    have hlen : w.length < N := by simp at hn; omega
    have hsum := hstep w hlen
    rw [hz] at hsum
    have zz := zero_children _ _ hsum.symm
    have hchild : C (w++[b])=0 := by
      cases b
      · exact zz.1
      · exact zz.2
    have hnext : (w++[b]).length+bs.length≤N := by simp at hn ⊢; omega
    simpa [List.append_assoc] using ih (w++[b]) hnext hchild

/-- Exact historical marked verifier at each legal leaf. -/
theorem native_zero_validation (F : Word) (N : Nat) (C : Word → Nat)
    (hroot : C []=0)
    (hstep : ∀ w, w.length<N → C w=C (w++[false])+C (w++[true]))
    (hleaf : ∀ a, a.length=N → C a=(if RawParser.verify F (a++[true]) then 1 else 0)) :
    ∀ a, a.length=N → RawParser.verify F (a++[true])=false := by
  intro a ha
  have h0 := prefix_zero C N hstep [] a (by simp [ha]) hroot
  simp only [List.nil_append] at h0
  have h1 := hleaf a ha
  cases h : RawParser.verify F (a++[true]) with
  | false => rfl
  | true => simp [h,h0] at h1

/-- Only zero-preserving edges, not exact #SAT, are needed to extract
a rejection. The relation is still explicitly certified at every prefix. -/
theorem prefix_zero_edge (C : Word → Nat) (N : Nat)
    (hstep : ∀ w, w.length < N → C w=0 → C (w++[false])=0 ∧ C (w++[true])=0) :
    ∀ w t, w.length+t.length≤N → C w=0 → C (w++t)=0 := by
  intro w t
  induction t generalizing w with
  | nil => simp
  | cons b bs ih =>
    intro hn hz
    have hlen : w.length < N := by simp at hn; omega
    have zz := hstep w hlen hz
    have hchild : C (w++[b])=0 := by
      cases b
      · exact zz.1
      · exact zz.2
    have hnext : (w++[b]).length+bs.length≤N := by simp at hn ⊢; omega
    simpa [List.append_assoc] using ih (w++[b]) hnext hchild

#print axioms zero_children
#print axioms zero_mod_no_wrap
#print axioms prefix_zero
#print axioms native_zero_validation
#print axioms prefix_zero_edge
end ATG.PaperII.BooleanCount2870
