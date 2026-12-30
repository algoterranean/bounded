import Std
namespace A3174

structure Edge where
  var : Nat
  clause : Nat
  positive : Bool
  deriving DecidableEq

def eval (x : Nat→Bool) (e : Edge) : Bool :=
  x e.var == e.positive

def occurred (a : List Edge) (v : Nat) : Prop := ∃ e∈a,e.var=v

def active (a b : List Edge) (v : Nat) : Prop :=
  occurred a v ∧ occurred b v

def seen (a : List Edge) (x : Nat→Bool) (c : Nat) : Bool :=
  a.any (fun e=>e.clause==c && eval x e)

theorem seen_append (a b : List Edge) (x : Nat→Bool) (c : Nat) :
    seen (a++b) x c=(seen a x c || seen b x c) := by
  simp [seen,List.any_append]

/-- Assignment past/future paste. No previously encountered variable is
changed; a shared variable must be retained in the frontier. -/
theorem occurred_any (a : List Edge) (v : Nat) :
    (a.any (fun e=>e.var==v))=true ↔ occurred a v := by
  simp [occurred,List.any_eq_true]

def paste (a : List Edge) (p z : Nat→Bool) : Nat→Bool :=
  fun v=>if a.any (fun e=>e.var==v) then p v else z v

theorem paste_left (a : List Edge) (p z : Nat→Bool) {e : Edge} (he:e∈a) :
    eval (paste a p z) e=eval p e := by
  have h : occurred a e.var:=⟨e,he,rfl⟩
  simp [eval,paste,(occurred_any a e.var).mpr h]

theorem paste_right (a b : List Edge) (p z : Nat→Bool)
    (eq : ∀ v,active a b v→p v=z v) {e : Edge} (he:e∈b) :
    eval (paste a p z) e=eval z e := by
  classical
  by_cases h:occurred a e.var
  · have hv:=eq e.var ⟨h,⟨e,he,rfl⟩⟩
    simp [eval,paste,(occurred_any a e.var).mpr h,hv]
  · have hf : (a.any (fun f=>f.var==e.var))=false := by
      cases hh : a.any (fun f=>f.var==e.var)
      · rfl
      · exact False.elim (h ((occurred_any a e.var).mp hh))
    simp [eval,paste,hf]

theorem seen_congr (a : List Edge) (x y : Nat→Bool) (c : Nat)
    (h : ∀ e∈a,eval x e=eval y e) : seen a x c=seen a y c := by
  unfold seen
  induction a with
  | nil=>rfl
  | cons e es ih=>
    simp only [List.any_cons]
    rw [h e (by simp)]
    rw [ih (fun f hf=>h f (by simp [hf]))]

/-- Exact preservation of all final clause statuses when replacing a
prefix by a representative agreeing on live variables and past flags. -/
theorem paste_status (a b : List Edge) (p z : Nat→Bool)
    (eq : ∀ v,active a b v→p v=z v)
    (flags : ∀ c,seen a p c=seen a z c) :
    ∀ c,seen (a++b) (paste a p z) c=seen (a++b) z c := by
  intro c
  rw [seen_append,seen_append,seen_congr a _ p c (fun e he=>paste_left a p z he),
      seen_congr b _ z c (fun e he=>paste_right a b p z eq he),flags c]

/-- Closed clauses are already true, unseen clauses already false, so
only active clauses' flags must be stored. -/
def clauseOccurred (a : List Edge) (c : Nat) : Prop := ∃ e∈a,e.clause=c
def clauseActive (a b : List Edge) (c : Nat) : Prop :=
  clauseOccurred a c ∧ clauseOccurred b c

theorem unseen_false (a : List Edge) (x : Nat→Bool) (c : Nat)
    (h:¬clauseOccurred a c) : seen a x c=false := by
  cases he:seen a x c
  · rfl
  · unfold seen at he
    obtain ⟨e,hm,hv⟩:=List.any_eq_true.mp he
    simp only [Bool.and_eq_true,beq_iff_eq] at hv
    exact False.elim (h ⟨e,hm,hv.1⟩)

theorem active_flags_enough (a b : List Edge) (p z : Nat→Bool)
    (eq : ∀ c,clauseActive a b c→seen a p c=seen a z c)
    (closedP : ∀ c,clauseOccurred a c→¬clauseOccurred b c→seen a p c=true)
    (closedZ : ∀ c,clauseOccurred a c→¬clauseOccurred b c→seen a z c=true) :
    ∀ c,seen a p c=seen a z c := by
  intro c
  classical
  by_cases ha:clauseOccurred a c
  · by_cases hb:clauseOccurred b c
    · exact eq c ⟨ha,hb⟩
    · rw [closedP c ha hb,closedZ c ha hb]
  · rw [unseen_false a p c ha,unseen_false a z c ha]

/-- Every complete satisfying continuation through one prefix survives
retention of any other candidate representative with equal live state. -/
theorem frontier_merge (a b : List Edge) (p z : Nat→Bool)
    (eqV : ∀ v,active a b v→p v=z v)
    (eqC : ∀ c,clauseActive a b c→seen a p c=seen a z c)
    (closedP : ∀ c,clauseOccurred a c→¬clauseOccurred b c→seen a p c=true)
    (closedZ : ∀ c,clauseOccurred a c→¬clauseOccurred b c→seen a z c=true)
    (sat : ∀ c,clauseOccurred (a++b) c→seen (a++b) z c=true) :
    ∀ c,clauseOccurred (a++b) c→seen (a++b) (paste a p z) c=true := by
  intro c hc
  rw [paste_status a b p z eqV (active_flags_enough a b p z eqC closedP closedZ) c]
  exact sat c hc

#print axioms seen_append
#print axioms paste_left
#print axioms paste_right
#print axioms unseen_false
#print axioms active_flags_enough
#print axioms frontier_merge
end A3174
