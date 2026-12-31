import GameShape3542

namespace G3510
open Classical
noncomputable section
set_option maxHeartbeats 3000000

-- First answer to this exact challenge pair. A repeated pair retains
-- both the prior submitted F,w and the complete seven-field reply.
def lookupMemo {Y R:Type}[DecidableEq Y](y:Y):List (Y×R)→Option R
  | []=>none
  | (v,r)::xs=>if y=v then some r else lookupMemo y xs

def goodLog {X Y R:Type}(Q:X→Y→R→Prop)(x:X)(xs:List (Y×R)):Prop:=
  ∀p∈xs,Q x p.1 p.2

def memoReply {Y R:Type}[DecidableEq Y](y:Y)(r:R)(xs:List (Y×R)):R:=
  (lookupMemo y xs).getD r

theorem lookup_good {X Y R:Type}[DecidableEq Y](Q:X→Y→R→Prop)(x:X)(y:Y)(r:R)
    (xs:List (Y×R))(h:goodLog Q x xs)(hl:lookupMemo y xs=some r):Q x y r:=by
  induction xs with
  | nil=>simp [lookupMemo] at hl
  | cons p xs ih=>
    rcases p with ⟨v,s⟩
    simp only [lookupMemo] at hl
    split at hl
    · rename_i hy
      have he:s=r:=Option.some.inj hl
      subst v;subst s
      exact h (y,r) (by simp)
    · exact ih (fun p hp=>h p (by simp [hp])) hl

theorem memo_valid {X Y R:Type}[DecidableEq Y](Q:X→Y→R→Prop)(x:X)(y:Y)(r:R)
    (xs:List (Y×R))(h:goodLog Q x xs)(hr:Q x y r):
    Q x y (memoReply y r xs):=by
  unfold memoReply
  cases hl:lookupMemo y xs with
  | none=>exact hr
  | some s=>exact lookup_good Q x y s xs h hl

theorem lookup_append_some {Y R:Type}[DecidableEq Y](y:Y)(r:R)(xs ys:List (Y×R))
    (h:lookupMemo y xs=some r):lookupMemo y (xs++ys)=some r:=by
  induction xs with
  | nil=>simp [lookupMemo] at h
  | cons p xs ih=>
    rcases p with ⟨a,b⟩
    by_cases he:y=a
    · simp [lookupMemo,he] at h ⊢;exact h
    · simp [lookupMemo,he] at h ⊢;exact ih h

theorem lookup_append_none {Y R:Type}[DecidableEq Y](y:Y)(xs ys:List (Y×R))
    (h:lookupMemo y xs=none):lookupMemo y (xs++ys)=lookupMemo y ys:=by
  induction xs with
  | nil=>rfl
  | cons p xs ih=>
    rcases p with ⟨a,b⟩
    by_cases he:y=a
    · simp [lookupMemo,he] at h
    · simp [lookupMemo,he] at h ⊢;exact ih h

theorem memo_new_lookup {Y R:Type}[DecidableEq Y](y:Y)(r:R)(xs:List (Y×R)):
    lookupMemo y (xs++[(y,memoReply y r xs)])=some (memoReply y r xs):=by
  cases h:lookupMemo y xs with
  | none=>
    rw [lookup_append_none y xs _ h]
    simp [lookupMemo]
  | some s=>
    rw [lookup_append_some y s xs _ h]
    simp [memoReply,h]

theorem extend_good {X Y R:Type}[DecidableEq Y](Q:X→Y→R→Prop)(x:X)(y:Y)(r:R)
    (xs:List (Y×R))(h:goodLog Q x xs)(hr:Q x y r):
    goodLog Q x (xs++[(y,memoReply y r xs)]):=by
  intro p hp
  simp only [List.mem_append,List.mem_singleton] at hp
  rcases hp with hp|rfl
  · exact h _ hp
  · exact memo_valid Q x y r xs h hr

-- The actual challenge key is a pair of exact natural words, not raw F
-- alone and not a digest of the submitted assignment.
def key (c:Challenge):Nat×Nat:=(c.F,c.w)
def fromKey (k:Nat×Nat):Challenge:=⟨k.1,k.2⟩
theorem key_exact (c c':Challenge):key c=key c'↔c=c':=by
  constructor
  · intro h;cases c;cases c';simp [key] at h ⊢;exact h
  · exact congrArg key

def keyGame (l:Lead)(k:Nat×Nat)(r:Reply):Prop:=Game l (fromKey k) r

theorem literal_memo_valid (l:Lead)(c:Challenge)(r:Reply)(xs:List ((Nat×Nat)×Reply))
    (h:goodLog keyGame l xs)(hr:Game l c r):
    Game l c (memoReply (key c) r xs):=by
  cases c with
  | mk F w=>exact memo_valid keyGame l (F,w) r xs h hr

-- Finite memoization extends to a single coherent total Skolem
-- interpretation. Outside the queried pairs its value is arbitrary.
def fillSkolem {Y R:Type}[DecidableEq Y](default:R)(xs:List (Y×R))(y:Y):R:=
  (lookupMemo y xs).getD default

theorem fillSkolem_exact {Y R:Type}[DecidableEq Y](default:R)(xs:List (Y×R))(y:Y)(r:R)
    (h:lookupMemo y xs=some r):fillSkolem default xs y=r:=by
  simp [fillSkolem,h]

theorem fillSkolem_valid {X Y R:Type}[DecidableEq Y](Q:X→Y→R→Prop)(x:X)(default:R)
    (xs:List (Y×R))(h:goodLog Q x xs)(y:Y)(hy:∃r,lookupMemo y xs=some r):
    Q x y (fillSkolem default xs y):=by
  obtain ⟨r,hr⟩:=hy
  rw [fillSkolem_exact default xs y r hr]
  exact lookup_good Q x y r xs h hr

#print axioms lookup_good
#print axioms memo_valid
#print axioms lookup_append_some
#print axioms memo_new_lookup
#print axioms extend_good
#print axioms literal_memo_valid
#print axioms fillSkolem_exact
#print axioms fillSkolem_valid
end
end G3510
