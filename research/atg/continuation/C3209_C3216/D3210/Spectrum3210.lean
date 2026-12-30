import Std
namespace ATG.Spectrum3210

-- Union of divisibility generators.
def Hit (ds:List Nat) (e:Nat) : Prop := ∃ d∈ds,d∣e

theorem upward (ds:List Nat)(e f:Nat)(h:Hit ds e)(hef:e∣f) :
    Hit ds f := by
  obtain ⟨d,hd,hde⟩:=h
  exact ⟨d,hd,Nat.dvd_trans hde hef⟩

theorem all_or_union_upward (sat:Prop)(ds:List Nat)(e f:Nat)
    (h:sat∨Hit ds e)(hef:e∣f) :
    sat∨Hit ds f := by
  rcases h with h|h
  · exact Or.inl h
  · exact Or.inr (upward ds e f h hef)

theorem singleton (d e:Nat) : Hit [d] e ↔ d∣e := by simp [Hit]

theorem union (ds ts:List Nat)(e:Nat) :
    Hit (ds++ts) e ↔ Hit ds e∨Hit ts e := by
  constructor
  · rintro ⟨d,hd,h⟩
    rcases List.mem_append.mp hd with hds|hts
    · exact Or.inl ⟨d,hds,h⟩
    · exact Or.inr ⟨d,hts,h⟩
  · rintro (⟨d,hd,h⟩|⟨d,hd,h⟩)
    · exact ⟨d,List.mem_append_left _ hd,h⟩
    · exact ⟨d,List.mem_append_right _ hd,h⟩

-- Physical source counts, selector with g≥3 gates and no dead
-- intermediate outputs, original clause/input guards.
def G (g P L C n : Nat) := g+P+L+2*C+4*n
def E (g P L C n : Nat) := 2+G g P L C n+C+n
def A (g P L C n : Nat) := 2+3*G g P L C n+C+n
def B (g P L C n : Nat) := G g P L C n+1+n+(if C+n>0 then 1 else 0)
def M (g P L C n : Nat) := E g P L C n + A g P L C n
def D (g P L C n : Nat) := 4*A g P L C n + B g P L C n

theorem g_gap (g P L C n : Nat)(hg:3≤g) :
    D g P L C n - 3*M g P L C n =
      g-3+P+L+3*n+(if C+n>0 then 1 else 0) := by
  unfold D M E A B G
  split <;> omega

theorem mode_order (g P L C n : Nat)(hg:3≤g) :
    3*M g P L C n < D g P L C n+1 := by
  unfold D M E A B G
  split <;> omega

theorem detector_defect (g P L C n : Nat)(hg:3≤g) :
    2*M g P L C n≤D g P L C n - M g P L C n := by
  unfold D M E A B G
  split <;> omega

#print axioms upward
#print axioms all_or_union_upward
#print axioms singleton
#print axioms union
#print axioms g_gap
#print axioms mode_order
#print axioms detector_defect
end ATG.Spectrum3210
