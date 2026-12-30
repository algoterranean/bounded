import ArenaBridge2553
namespace EFNative2545

abbrev EFResult := Nat × Nat × Nat × Nat
abbrev LoopState := MProd (Option EFResult) (MProd Cursor (MProd Nat (MProd (Array Nat) (MProd Nat Nat))))
abbrev TinyState := MProd (Option EFResult) PUnit

def envStep (A : Arena) (n j : Nat) (_ : TinyState) : Option (ForInStep TinyState) := do
  let v ← A.mv[j]?
  if v>n then none else some (.yield ⟨none, PUnit.unit⟩)

def pairStep (A : Arena) (ls env : Array Nat) (x : Pat × Nat) (_ : TinyState) :
    Option (ForInStep TinyState) := do
  let old ← ls[x.2]?
  let expect ← pnode A env x.1
  if old != expect then none else some (.yield ⟨none, PUnit.unit⟩)

theorem envLoop_ok {A n s t} {xs : List Nat}
    (h : forIn xs s (envStep A n)=some t) :
    (s.fst=none → t.fst=none) ∧ ∀ j∈xs,∃ m,A.mv[j]?=some m ∧ m≤n := by
  induction xs generalizing s with
  | nil => simp at h;subst t; simp
  | cons j js ih =>
    rw [List.forIn_cons] at h
    cases he:envStep A n j s with
    | none => simp [he] at h
    | some u =>
      have hu : ∃ m,A.mv[j]?=some m ∧ m≤n ∧ u=.yield ⟨none,PUnit.unit⟩ := by
        unfold envStep at he
        cases hv:A.mv[j]? with
        | none => simp [hv] at he
        | some m =>
          simp [hv] at he
          exact ⟨m,rfl,he.1,he.2.symm⟩
      obtain ⟨m,hm,hn,rfl⟩:=hu
      simp [he] at h
      obtain ⟨h0,h1⟩:=ih h
      constructor
      · intro _
        exact h0 rfl
      · intro k hk
        rcases List.mem_cons.mp hk with rfl|hk
        · exact ⟨m,hm,hn⟩
        · exact h1 k hk

theorem pairLoop_eq {A ls env s t} {xs : List (Pat × Nat)}
    (h : forIn xs s (pairStep A ls env)=some t) (hs:s.fst=none) :
    t.fst=none ∧ forIn xs () (premStep A ls env)=some () := by
  induction xs generalizing s with
  | nil => simp at h;subst t; simp [hs]
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    cases he:pairStep A ls env x s with
    | none => simp [he] at h
    | some u =>
      have hu : u=.yield ⟨none,PUnit.unit⟩ ∧ premStep A ls env x ()=some (.yield ()) := by
        unfold pairStep at he
        unfold premStep
        cases hl:ls[x.2]? with
        | none => simp [hl] at he
        | some k =>
          cases hp:pnode A env x.1 with
          | none => simp [hl,hp] at he
          | some z =>
            simp [hl,hp] at he
            simp [he.1,he.2]
      obtain ⟨rfl,hprem⟩:=hu
      simp [he] at h
      obtain ⟨h0,h1⟩:=ih h rfl
      exact ⟨h0,by simp [List.forIn_cons,hprem,h1]⟩

def manyStep (s : MProd (Array Nat) Cursor) : Option (ForInStep (MProd (Array Nat) Cursor)) := do
  let (j,r) ← readNat s.snd
  some (.yield ⟨s.fst.push j,r⟩)

theorem manyLoop_size {xs : List Nat} {s t}
    (h : forIn xs s (fun _ s=>manyStep s)=some t) :
    t.fst.size=s.fst.size+xs.length := by
  induction xs generalizing s with
  | nil => simp at h;subst t;simp
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    cases he:manyStep s with
    | none => simp [he] at h
    | some u =>
      have hu:∃ c j,u=.yield ⟨s.fst.push j,c⟩ := by
        unfold manyStep at he
        cases hn:readNat s.snd with
        | none => simp [hn] at he
        | some p =>
          obtain ⟨j,c⟩:=p
          simp [hn] at he
          exact ⟨c,j,he.symm⟩
      obtain ⟨c,j,rfl⟩:=hu
      simp [he] at h
      have ht:=ih h
      simp at ht ⊢
      omega

theorem manyNat_size {n c a r} (h : manyNat n c=some (a,r)) :
    a.size=n := by
  unfold manyNat at h
  split at h
  · contradiction
  · change ((forIn [:n] (⟨#[],c⟩ : MProd (Array Nat) Cursor) (fun _ s=>manyStep s)).bind
      (fun s=>some (s.fst,s.snd)))=some (a,r) at h
    obtain ⟨s,hs,h⟩:=Option.bind_eq_some_iff.mp h
    have h1:s.fst=a := by simpa using congrArg Prod.fst (Option.some.inj h)
    rw [Std.Range.forIn_eq_forIn_range'] at hs
    have h2:=manyLoop_size hs
    simpa [h1] using h2

def lineInv (base : Nat) (fs : Array Form) (s : LoopState) : Prop :=
  s.fst=none ∧ ∃ db, Derives base s.snd.snd.snd.snd.fst db ∧
    LinesRel fs s.snd.snd.snd.fst db

-- Isolate local successful branch (all fields and constraints retained).
def branch (A : Arena) (k rule np : Nat) (prem : Array Nat) (r : Cursor)
    (n exts : Nat) (ls : Array Nat) : Option (Cursor × Nat × Nat) :=
    if rule=100 then do
      if np != 0 then none else
      let (z,r) ← readNat r
      let (a,r) ← readLit r
      let (b,r) ← readLit r
      if z != n+1 || max a.1 b.1>n then none else
      let zf ← node A 2 z 0
      let af ← lnode A a
      let bf ← lnode A b
      let gate ← node A 5 af bf
      let eq ← node A 7 zf gate
      if k != eq then none else
      some (r,z,exts+1)
    else do
      let (arity,ps,out) ← rules[rule]?
      if np != ps.length then none else
      let (env,r) ← manyNat arity r
      let s ← forIn env (⟨none,PUnit.unit⟩ : TinyState) (envStep A n)
      if s.fst.isSome then none else
      let t ← forIn (ps.zip prem.toList) (⟨none,PUnit.unit⟩ : TinyState) (pairStep A ls env)
      if t.fst.isSome then none else
      let k' ← pnode A env out
      if k != k' then none else
      some (r,n,exts)

def recordStep (A : Arena) (cap : Nat) (s : LoopState) : Option (ForInStep LoopState) := do
      let (k,r) ← readNat s.snd.fst
      let (rule,r) ← readNat r
      let (np,r) ← readNat r
      let (prem,r) ← manyNat np r
      let mv ← A.mv[k]?
      let (c,n,exts) ← branch A k rule np prem r s.snd.snd.snd.snd.fst s.snd.snd.fst s.snd.snd.snd.fst
      if mv>n then none else
      let total:=s.snd.snd.snd.snd.snd+(←A.sz[k]?)
      if total>cap then none else
      some (.yield ⟨none,c,exts,s.snd.snd.snd.fst.push k,n,total⟩)

def checkFactored (raw proof : ByteArray) : Option EFResult := do
  if proof.size=0 || proof[proof.size-1]! != 1 then none else
  let cap:=(raw.size+proof.size+1)^3
  let (A,r) ← readArena cap {w:=proof}
  let (cnf,n) ← parseRaw raw
  let tgt ← target A cnf
  let (count,c) ← readNat r
  if count>c.w.size-c.i-1 then none else
  let s ← forIn [:count] (⟨none,c,0,#[],n,0⟩ : LoopState) (fun _ s=>recordStep A cap s)
  let ⟨c,exts,ls,_,total⟩:=s.snd
  match s.fst with
  | some a=>a
  | none =>
    let (endLine,tailC) ← readNat c
    if tailC.i+1 != proof.size || ls[endLine]? != some tgt then none
    else some (A.sz.size,ls.size,exts,total)

theorem bind_ite {α β : Type} {p : Prop} [Decidable p] (a b : Option α) (f : α→Option β):
    (if p then a else b).bind f = if p then a.bind f else b.bind f := by
  split <;> rfl

theorem env_cont {A n} (xs : Array Nat) {α : Type} (f : Option α) (g : EFResult → Option α) :
    (forIn xs (⟨none,PUnit.unit⟩ : TinyState) (envStep A n)).bind
      (fun s=>match s.fst with | none=>f | some a=>g a) =
    (forIn xs (⟨none,PUnit.unit⟩ : TinyState) (envStep A n)).bind
      (fun s=>if s.fst.isSome then none else f) := by
  cases h:forIn xs (⟨none,PUnit.unit⟩ : TinyState) (envStep A n) with
  | none => rfl
  | some t =>
    rw [←Array.forIn_toList] at h
    have h0: t.fst=none := (envLoop_ok h).1 rfl
    simp [h0]

theorem pair_cont {A ls env} (xs : List (Pat × Nat)) {α : Type} (f : Option α) (g : EFResult → Option α) :
    (forIn xs (⟨none,PUnit.unit⟩ : TinyState) (pairStep A ls env)).bind
      (fun s=>match s.fst with | none=>f | some a=>g a) =
    (forIn xs (⟨none,PUnit.unit⟩ : TinyState) (pairStep A ls env)).bind
      (fun s=>if s.fst.isSome then none else f) := by
  cases h:forIn xs (⟨none,PUnit.unit⟩ : TinyState) (pairStep A ls env) with
  | none => rfl
  | some t =>
    have h0 : t.fst=none := (pairLoop_eq h rfl).1
    simp [h0]

end EFNative2545
