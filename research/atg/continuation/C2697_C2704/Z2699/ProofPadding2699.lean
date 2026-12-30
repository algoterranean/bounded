import EFNative2545
namespace ProofPadding2699
open EFNative2545

/-- Literal checker inserts a fresh unused variable node. Its bit-length
cost must fit the checker resource cap, rather than be silently ignored. -/
theorem push_fresh_var (A : Arena) (cap z : Nat)
    (hf : A.ids.contains (2,z,0)=false) (hz : z≠0) (hc : 2+Nat.log2 z≤cap) :
    pushNode A cap 2 z 0=some
      ⟨A.ids.insert (2,z,0) A.sz.size,A.sz.push (2+Nat.log2 z),A.mv.push z⟩ := by
  simp [pushNode,hf,hz,Nat.not_lt_of_ge hc]

theorem push_keeps_old_key (A : Arena) (z op a b : Nat)
    (hne : (op,a,b) ≠ (2,z,0)) :
    node ⟨A.ids.insert (2,z,0) A.sz.size,A.sz.push (2+Nat.log2 z),A.mv.push z⟩ op a b
      = node A op a b := by
  simp [node,Std.HashMap.getElem?_insert]
  intro h1 h2 h3
  exact (hne (by simp [←h1,←h2,←h3])).elim

theorem push_keeps_old_sz (A : Arena) (z i : Nat) (hi : i<A.sz.size) :
    (A.sz.push (2+Nat.log2 z))[i]?=A.sz[i]? := by
  simp [Array.getElem?_push,show i≠A.sz.size from by omega]

theorem push_keeps_old_mv (A : Arena) (z i : Nat) (hi : i<A.mv.size) :
    (A.mv.push z)[i]?=A.mv[i]? := by
  simp [Array.getElem?_push,show i≠A.mv.size from by omega]

theorem two_distinct_labels (k : Nat) : 2*k ≠ 2*k+1 := by omega
theorem label_view (k : Nat) (b : Bool) :
    (2*k+(if b then 1 else 0)) % 2 = (if b then 1 else 0) := by cases b <;> simp <;> omega

/-- Existing accepted proof cap is not preserved by decoration automatically:
strict slack is needed for actual raw physical size. -/
theorem decoration_paid (old extra cap : Nat) (h : old+extra≤cap) :
    old≤cap ∧ old+extra≤cap := ⟨by omega,h⟩

#print axioms push_fresh_var
#print axioms push_keeps_old_key
#print axioms push_keeps_old_sz
#print axioms push_keeps_old_mv
#print axioms two_distinct_labels
#print axioms label_view
#print axioms decoration_paid
end ProofPadding2699
