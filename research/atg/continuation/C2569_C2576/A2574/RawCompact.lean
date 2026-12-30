import Std

namespace ATG.RawCompact2574

abbrev Lit := Nat × Bool
abbrev Formula := List (List Lit)

def litTrue (w : Nat → Bool) (l : Lit) : Bool := w l.1 == l.2
def clauseTrue (w : Nat → Bool) (cl : List Lit) : Bool := cl.any (litTrue w)
def sat (w : Nat → Bool) (f : Formula) : Bool := f.all (clauseTrue w)

def padLit (V : Nat) (l : Lit) : List Lit := [l, (2*V-1-l.1,true)]
def padClause (V : Nat) (cl : List Lit) : List Lit := cl.flatMap (padLit V)
def pins (V : Nat) : Formula := (List.range V).map (fun j => [(V+j,false)])
def liftF (V : Nat) (f : Formula) : Formula := f.map (padClause V) ++ pins V

def lTokens (l : Lit) : Nat := l.1+3

theorem pair_length (V : Nat) (l : Lit) (h : l.1 < V) :
    lTokens l + lTokens (2*V-1-l.1,true) = 2*V+5 := by
  simp [lTokens]
  omega

theorem dummy_range (V : Nat) (l : Lit) (h : l.1 < V) :
    V ≤ 2*V-1-l.1 ∧ 2*V-1-l.1 < 2*V := by omega

theorem clause_sat (V : Nat) (cl : List Lit) (w : Nat → Bool)
    (h : ∀ l ∈ cl, l.1 < V) (pin : ∀ j, V ≤ j → j < 2*V → w j = false) :
    clauseTrue w (padClause V cl) = clauseTrue w cl := by
  induction cl with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨hlo,hhi⟩ := dummy_range V l (h l (by simp))
    have hd : w (2*V-1-l.1) = false := pin _ hlo hhi
    have ht : ∀ l' ∈ ls, l'.1 < V := by
      intro l' hl'; exact h l' (by simp [hl'])
    change clauseTrue w (padLit V l ++ padClause V ls) = _
    simp only [padLit, clauseTrue, List.any_append, List.any_cons, List.any_nil,
      Bool.or_false, litTrue, hd]
    have hr := ih ht
    unfold clauseTrue at hr
    rw [hr]; simp

theorem pins_false (V : Nat) (w : Nat → Bool) (hp : sat w (pins V) = true) :
    ∀ j, V ≤ j → j < 2*V → w j = false := by
  intro j hlo hhi
  have hj : j-V < V := by omega
  have he : V+(j-V)=j := by omega
  simp [sat,pins,List.all_eq_true] at hp
  have h := hp (j-V) hj
  simpa [clauseTrue,litTrue,he] using h

theorem sat_project (V : Nat) (f : Formula) (w : Nat → Bool)
    (h : ∀ cl ∈ f, ∀ l ∈ cl, l.1 < V)
    (hw : sat w (liftF V f) = true) : sat w f = true := by
  have hs : sat w (f.map (padClause V)) = true ∧ sat w (pins V) = true := by
    simpa [sat,liftF,Bool.and_eq_true] using hw
  have hp := pins_false V w hs.2
  apply List.all_eq_true.mpr
  intro cl hcl
  have hx := List.all_eq_true.mp hs.1 (padClause V cl) (List.mem_map.mpr ⟨cl,hcl,rfl⟩)
  rwa [clause_sat V cl w (h cl hcl) hp] at hx

theorem pin_prefix_step (V j : Nat) :
    2*(j+1)*(V+5) + j*(j+1) =
    2*j*(V+5)+j*(j-1)+2*(V+j+5) := by
  cases j with
  | zero => simp
  | succ j => simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm]; omega

#print axioms pair_length
#print axioms dummy_range
#print axioms clause_sat
#print axioms pins_false
#print axioms sat_project
#print axioms pin_prefix_step

end ATG.RawCompact2574
