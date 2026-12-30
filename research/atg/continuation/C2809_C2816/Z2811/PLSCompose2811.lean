import Std
namespace Z2811

-- Two sequential local searches. Second-stage instance depends on
-- first-stage state; restarting it is charged against lexicographic cost.
structure LocalTask (X S Y : Type) where
  feasible : X → S → Prop
  initial : X → S
  next : X → S → S
  cost : X → S → Nat
  result : X → S → Y
  init_ok : ∀ x,feasible x (initial x)
  next_ok : ∀ x s,feasible x s→feasible x (next x s)
  descent : ∀ x s,feasible x s→next x s=s∨cost x (next x s)<cost x s

variable {X S Y T Z : Type}
variable (A:LocalTask X S Y)(B:LocalTask Y T Z)

def pairFeasible (x:X)(st:S×T):Prop:=
  A.feasible x st.1∧B.feasible (A.result x st.1) st.2

def pairInitial (x:X):S×T:=
  let s:=A.initial x
  (s,B.initial (A.result x s))

def pairNext [DecidableEq S] (x:X)(st:S×T):S×T:=
  let s:=A.next x st.1
  if s=st.1 then (st.1,B.next (A.result x st.1) st.2)
  else (s,B.initial (A.result x s))

def pairCost (cap:X→Nat)(x:X)(st:S×T):Nat:=
  A.cost x st.1*(cap x+1)+B.cost (A.result x st.1) st.2

theorem pair_init_feasible (x:X):pairFeasible A B x (pairInitial A B x):=
  ⟨A.init_ok x,B.init_ok _⟩

theorem pair_next_feasible [DecidableEq S] (x:X)(st:S×T)(h:pairFeasible A B x st):
    pairFeasible A B x (pairNext A B x st):=by
  unfold pairNext
  dsimp
  split
  · exact ⟨h.1,B.next_ok _ _ h.2⟩
  · exact ⟨A.next_ok _ _ h.1,B.init_ok _⟩

theorem lex_descent {c c' d d' cap:Nat}(h:c'<c)(hb':d'≤cap):
    c'*(cap+1)+d'<c*(cap+1)+d:=by
  have hmul: (c'+1)*(cap+1)≤c*(cap+1):=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul] at hmul
  omega

theorem pair_descent [DecidableEq S] (cap:X→Nat)
    (hcap:∀x st,pairFeasible A B x st→B.cost (A.result x st.1) st.2≤cap x)
    (x:X)(st:S×T)(h:pairFeasible A B x st):
    pairNext A B x st=st∨pairCost A B cap x (pairNext A B x st)<pairCost A B cap x st:=by
  unfold pairNext
  dsimp
  split
  · rcases B.descent _ _ h.2 with he|hlt
    · left;exact Prod.ext rfl he
    · right;unfold pairCost;exact Nat.add_lt_add_left hlt _
  · rename_i hs
    right
    have ha:=A.descent x st.1 h.1
    have hlt: A.cost x (A.next x st.1)< A.cost x st.1:=ha.resolve_left hs
    have hbound:=hcap x (A.next x st.1,B.initial (A.result x (A.next x st.1)))
      ⟨A.next_ok _ _ h.1,B.init_ok _⟩
    exact lex_descent hlt hbound

theorem pair_local_exact [DecidableEq S] (x:X)(st:S×T):
    pairNext A B x st=st ↔
    A.next x st.1=st.1 ∧ B.next (A.result x st.1) st.2=st.2:=by
  unfold pairNext
  dsimp
  split
  · rename_i hs
    exact ⟨fun h=>⟨hs,congrArg Prod.snd h⟩,fun h=>Prod.ext rfl h.2⟩
  · rename_i hs
    exact ⟨fun h=>False.elim (hs (congrArg Prod.fst h)),fun h=>False.elim (hs h.1)⟩

def compose [DecidableEq S] (cap:X→Nat)
    (hcap:∀x st,pairFeasible A B x st→B.cost (A.result x st.1) st.2≤cap x):
    LocalTask X (S×T) Z where
  feasible:=pairFeasible A B
  initial:=pairInitial A B
  next:=pairNext A B
  cost:=pairCost A B cap
  result x st:=B.result (A.result x st.1) st.2
  init_ok:=pair_init_feasible A B
  next_ok:=pair_next_feasible A B
  descent:=pair_descent A B cap hcap

theorem compose_reduction [DecidableEq S] (cap:X→Nat)
    (hcap:∀x st,pairFeasible A B x st→B.cost (A.result x st.1) st.2≤cap x)
    (R:X→Y→Prop)(Q:Y→Z→Prop)
    (hA:∀x s,A.feasible x s→A.next x s=s→R x (A.result x s))
    (hB:∀y t,B.feasible y t→B.next y t=t→Q y (B.result y t))
    (x:X)(st:S×T)
    (hf:(compose A B cap hcap).feasible x st)
    (hloc:(compose A B cap hcap).next x st=st):
    R x (A.result x st.1)∧Q (A.result x st.1) ((compose A B cap hcap).result x st):=by
  have h:= (pair_local_exact A B x st).mp hloc
  exact ⟨hA _ _ hf.1 h.1,hB _ _ hf.2 h.2⟩

#print axioms pair_init_feasible
#print axioms pair_next_feasible
#print axioms lex_descent
#print axioms pair_descent
#print axioms pair_local_exact
#print axioms compose_reduction
end Z2811
