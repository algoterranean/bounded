import Std
namespace ATG.BranchScore3251

/-- A complete binary search tree has separate suffix subtrees.
One node's Boolean truth depends on the actual previous labels. -/
abbrev Tree := List Bool → Bool

def join (b:Bool)(left right:Tree) : Tree
  | [] => b
  | false::xs => left xs
  | true::xs => right xs

def truthful (p:Tree) : List Bool→Prop
  | [] => True
  | b::bs => p []=b ∧ truthful (fun xs=>p (b::xs)) bs

def feasible (p:Tree) : List Bool→Prop
  | [] => True
  | b::bs => (b=true→p []=true) ∧ feasible (fun xs=>p (b::xs)) bs

inductive Greater : List Bool→List Bool→Prop
  | head (xs ys:List Bool) : Greater (true::xs) (false::ys)
  | tail {xs ys:List Bool} (b:Bool) : Greater xs ys→Greater (b::xs) (b::ys)

theorem truth_exists (xs:List Bool) : ∃ p:Tree,truthful p xs := by
  induction xs with
  | nil => exact ⟨fun _=>false,True.intro⟩
  | cons b bs ih =>
    obtain ⟨q,hq⟩:=ih
    cases b with
    | false => exact ⟨join false q (fun _=>false),rfl,hq⟩
    | true => exact ⟨join true (fun _=>false) q,rfl,hq⟩

theorem all_true_feasible (xs:List Bool) : feasible (fun _=>true) xs := by
  induction xs with
  | nil => exact True.intro
  | cons b bs ih => exact ⟨fun _=>rfl,ih⟩

/-- Every lex-higher path can be made truthful while the lower path
is feasible for that SAME actual predicate. -/
theorem realize_pair {xs ys:List Bool} (h:Greater xs ys) :
    ∃ p:Tree, truthful p xs ∧ feasible p ys := by
  induction h with
  | head xs ys =>
    obtain ⟨q,hq⟩:=truth_exists xs
    refine ⟨join true (fun _=>true) q,⟨rfl,hq⟩,?_⟩
    exact ⟨fun h=>by contradiction,all_true_feasible ys⟩
  | tail b _ ih =>
    obtain ⟨q,ht,hf⟩:=ih
    cases b with
    | false =>
      exact ⟨join false q (fun _=>true),⟨rfl,ht⟩,⟨fun h=>by contradiction,hf⟩⟩
    | true =>
      exact ⟨join true (fun _=>true) q,⟨rfl,ht⟩,⟨fun _=>rfl,hf⟩⟩

theorem truthful_feasible (p:Tree)(xs:List Bool)(h:truthful p xs) :
    feasible p xs := by
  induction xs generalizing p with
  | nil => exact True.intro
  | cons b bs ih =>
    exact ⟨fun hb=>h.1.trans hb,ih _ h.2⟩

/-- The real binary-search replies are lex-maximal among allowed
positive-only branches of the same depth. -/
theorem truth_greater (p:Tree)(xs ys:List Bool)
    (hl:xs.length=ys.length)(ht:truthful p xs)(hf:feasible p ys)(hn:xs≠ys) :
    Greater xs ys := by
  induction xs generalizing p ys with
  | nil => cases ys <;> simp_all
  | cons a as ih =>
    cases ys with
    | nil => simp at hl
    | cons b bs =>
      have hlen:as.length=bs.length:=by simpa using hl
      cases a <;> cases b
      · exact Greater.tail false (ih _ _ hlen ht.2 hf.2 (fun e=>hn (by rw [e])))
      · have hp:p []=true:=hf.1 rfl
        have : false=true:=ht.1.symm.trans hp
        contradiction
      · exact Greater.head _ _
      · exact Greater.tail true (ih _ _ hlen ht.2 hf.2 (fun e=>hn (by rw [e])))

/-- Abstract score guarantee forces strict lex discrimination,
not merely maximizing the count of YES labels. -/
theorem scores_strict (score:List Bool→Nat)
    (good:∀ p xs ys,truthful p xs→feasible p ys→
       xs.length=ys.length→xs≠ys→score ys<score xs)
    {xs ys:List Bool}(h:Greater xs ys)
    (hl:xs.length=ys.length)(hn:xs≠ys) :
    score ys<score xs := by
  obtain ⟨p,ht,hf⟩:=realize_pair h
  exact good p xs ys ht hf hl hn

theorem strict_levels (s:Nat→Nat)(n:Nat)
    (h:∀ i,i<n→s i<s (i+1)) : s 0+n≤s n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1:=ih (fun i hi=>h i (by omega))
    have h2:=h n (by omega)
    omega

/-- Integer weights paying every lower branch must be superincreasing.
A physically duplicated count roster then has exponential length. -/
def super : List Nat→Prop
  | [] => True
  | w::ws => ws.sum<w ∧ super ws

theorem super_sum (ws:List Nat)(h:super ws) : 2^ws.length≤ws.sum+1 := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    have h1:=ih h.2
    have h2:=h.1
    simp only [List.length_cons,List.sum_cons,Nat.pow_succ]
    omega

#print axioms super_sum
#print axioms truth_exists
#print axioms all_true_feasible
#print axioms realize_pair
#print axioms truthful_feasible
#print axioms truth_greater
#print axioms scores_strict
#print axioms strict_levels
end ATG.BranchScore3251
