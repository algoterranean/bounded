import Std
namespace ATG.G2580.DFS
abbrev Word := List Bool

/-- The certificate test is independent of witness validity.
Each good negative receipt cuts an entire prefix subtree. -/
def dfs (neg valid : Word→Bool) : Nat→Word→Option Word × Nat
  | 0,p =>
    if neg p then (none,1) else if valid p then (some p,1) else (none,1)
  | r+1,p =>
    if neg p then (none,1) else
    let l := dfs neg valid r (p++[false])
    match l.1 with
    | some w => (some w,1+l.2)
    | none =>
      let rr := dfs neg valid r (p++[true])
      (rr.1,1+l.2+rr.2)

def NoValid (valid : Word→Bool) (p : Word) (r : Nat) : Prop :=
  ∀ x : Word, x.length=r → valid (p++x)=false

/-- No earlier leaf in prefix order is valid. Formulated via the actual
first-left sibling cylinders rather than a rank certificate. -/
def FirstLeft (valid : Word→Bool) (p : Word) : Word→Prop
  | [] => True
  | false::xs => FirstLeft valid (p++[false]) xs
  | true::xs => NoValid valid (p++[false]) xs.length ∧
      FirstLeft valid (p++[true]) xs

/-- A missed negative sibling root may force visiting its full binary
subtree. A proved negative sibling costs exactly one node. -/
def siblingCost (neg : Word→Bool) (p : Word) : Word→Nat
  | [] => 0
  | false::xs => siblingCost neg (p++[false]) xs
  | true::xs => (if neg (p++[false]) then 1 else 2^(xs.length+1)-1) +
                  siblingCost neg (p++[true]) xs

theorem dfs_full_bound (neg valid : Word→Bool) (r : Nat) (p : Word) :
    (dfs neg valid r p).2≤2^(r+1)-1 := by
  induction r generalizing p with
  | zero =>
    unfold dfs
    split
    · simp
    · split <;> simp
  | succ r ih =>
    have hl:=ih (p++[false])
    have hr:=ih (p++[true])
    simp only [dfs]
    split
    · have hh : 1≤2^(r+1+1)-1 := by
        rw [Nat.pow_succ]
        have hp : 1≤2^(r+1) := Nat.one_le_pow _ _ (by decide)
        omega
      exact hh
    · split
      · rw [Nat.pow_succ]
        have hp : 1≤2^(r+1) := Nat.one_le_pow _ _ (by decide)
        omega
      · rw [Nat.pow_succ]
        have hp : 1≤2^(r+1) := Nat.one_le_pow _ _ (by decide)
        omega

theorem dfs_none (neg valid : Word→Bool) (r : Nat) (p : Word)
    (h : NoValid valid p r) : (dfs neg valid r p).1=none := by
  induction r generalizing p with
  | zero =>
    have he := h [] rfl
    simp at he
    simp [dfs,he]
  | succ r ih =>
    have hleft : NoValid valid (p++[false]) r := by
      intro x hx
      have hh := h (false::x) (by simp [hx])
      simpa [List.append_assoc] using hh
    have hright : NoValid valid (p++[true]) r := by
      intro x hx
      have hh := h (true::x) (by simp [hx])
      simpa [List.append_assoc] using hh
    have hl:=ih _ hleft
    have hr:=ih _ hright
    cases hn : neg p <;> simp [dfs,hl,hr,hn]

/-- Soundness is only needed on prefixes of a real witness. This is
exactly what actual accepted resolution/EF negative receipts supply. -/
def SoundNeg (neg valid : Word→Bool) : Prop :=
  ∀ p x : Word, valid (p++x)=true → neg p=false

theorem first_left_dfs (neg valid : Word→Bool) (sound : SoundNeg neg valid)
    (p x : Word) (hv : valid (p++x)=true) (first : FirstLeft valid p x) :
    (dfs neg valid x.length p).1=some (p++x) ∧
    (dfs neg valid x.length p).2≤x.length+1+siblingCost neg p x := by
  induction x generalizing p with
  | nil =>
    have hn := sound p [] hv
    simp at hv
    simp [dfs,hn,hv,siblingCost]
  | cons b xs ih =>
    have hn := sound p (b::xs) hv
    cases b with
    | false =>
      have hv' : valid ((p++[false])++xs)=true := by simpa [List.append_assoc] using hv
      have hfirst : FirstLeft valid (p++[false]) xs := first
      obtain ⟨hfind,hcost⟩ := ih _ hv' hfirst
      simp [dfs,hn,hfind,siblingCost,List.append_assoc]
      omega
    | true =>
      have hv' : valid ((p++[true])++xs)=true := by simpa [List.append_assoc] using hv
      have hfirst : NoValid valid (p++[false]) xs.length ∧ FirstLeft valid (p++[true]) xs := first
      have hnone := dfs_none neg valid xs.length (p++[false]) hfirst.1
      have hlcost : (dfs neg valid xs.length (p++[false])).2≤
          (if neg (p++[false]) then 1 else 2^(xs.length+1)-1) := by
        cases hneg : neg (p++[false])
        · simpa [hneg] using dfs_full_bound neg valid xs.length (p++[false])
        · cases xs <;> simp [dfs,hneg]
      obtain ⟨hfind,hcost⟩ := ih _ hv' hfirst.2
      simp [dfs,hn,hnone,hfind,siblingCost,List.append_assoc]
      omega

#print axioms dfs_full_bound
#print axioms dfs_none
#print axioms first_left_dfs
end ATG.G2580.DFS
