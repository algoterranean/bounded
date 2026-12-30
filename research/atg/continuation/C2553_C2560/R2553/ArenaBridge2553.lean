import EFNative2545
namespace EFNative2545

def keyForm (fs : Array Form) (op a b : Nat) : Option Form :=
  match op with
  | 0 => some .bot
  | 1 => some .top
  | 2 => some (.var a)
  | 3 => (fs[a]?).map Form.neg
  | 4 => do some (.disj (←fs[a]?) (←fs[b]?))
  | 5 => do some (.conj (←fs[a]?) (←fs[b]?))
  | 6 => do some (.imp (←fs[a]?) (←fs[b]?))
  | 7 => do some (.iff (←fs[a]?) (←fs[b]?))
  | _ => none

/-- Ghost expansion: the actual key map returns its expanded formula,
    and actual maximum-variable metadata is exact. -/
structure ArenaRel (A : Arena) (fs : Array Form) : Prop where
  size : A.sz.size = fs.size
  mvSize : A.mv.size = fs.size
  mv : ∀ (i : Nat), A.mv[i]? = (fs[i]?).map maxVar
  get : ∀ (op a b i : Nat), node A op a b=some i →
    ∃ f, fs[i]?=some f ∧ keyForm fs op a b=some f

theorem empty_arena : ArenaRel ({} : Arena) #[] := by
  constructor
  · rfl
  · rfl
  · intro i
    simp
  · intro op a b i h
    simp [node] at h

theorem lookup_form_mono {fs : Array Form} {i : Nat} {f g : Form}
    (h : fs[i]?=some f) : (fs.push g)[i]?=some f := by
  obtain ⟨hi,_⟩:=Array.getElem?_eq_some_iff.mp h
  have hn : i ≠ fs.size := by omega
  simp [Array.getElem?_push,h,hn]

theorem keyForm_mono {fs : Array Form} {op a b : Nat} {f g : Form}
    (h : keyForm fs op a b = some f) :
    keyForm (fs.push g) op a b = some f := by
  by_cases hlarge : op≥8
  · have hr : ∃ k, op=k+8 := ⟨op-8,by omega⟩
    obtain ⟨k,rfl⟩:=hr
    simp [keyForm] at h
  · have hc : op=0∨op=1∨op=2∨op=3∨op=4∨op=5∨op=6∨op=7 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h
    · exact h
    · exact h
    · cases ha:fs[a]? with
      | none => simp [keyForm,ha] at h
      | some q =>
        simp [keyForm,ha] at h
        simpa [keyForm,lookup_form_mono ha] using h
    all_goals
      cases ha:fs[a]? with
      | none => simp [keyForm,ha] at h
      | some q =>
        cases hb:fs[b]? with
        | none => simp [keyForm,ha,hb] at h
        | some r =>
          simp [keyForm,ha,hb] at h
          simpa [keyForm,lookup_form_mono ha,lookup_form_mono hb] using h

def EnvRel (fs : Array Form) (env : Array Nat) (ef : Nat → Form) : Prop :=
  ∀ (j i : Nat), env[j]?=some i → fs[i]?=some (ef j)

theorem pnode_bridge {A fs env ef p i}
    (hA : ArenaRel A fs) (he : EnvRel fs env ef)
    (h : pnode A env p = some i) :
    fs[i]?=some (instantiate ef p) := by
  induction p generalizing i with
  | bot =>
    obtain ⟨f,hf,hkey⟩:=hA.get 0 0 0 i h
    simp [keyForm] at hkey
    simpa [instantiate,hkey] using hf
  | top =>
    obtain ⟨f,hf,hkey⟩:=hA.get 1 0 0 i h
    simp [keyForm] at hkey
    simpa [instantiate,hkey] using hf
  | slot j => exact he j i h
  | neg a ih =>
    change (pnode A env a).bind (fun j=>node A 3 j 0)=some i at h
    obtain ⟨j,hj,hlook⟩:=Option.bind_eq_some_iff.mp h
    obtain ⟨f,hf,hkey⟩:=hA.get 3 j 0 i hlook
    have hsub := ih hj
    simp [keyForm,hsub] at hkey
    simpa [instantiate,hkey] using hf
  | disj a b ia ib =>
    change (pnode A env a).bind (fun j=>(pnode A env b).bind (fun k=>node A 4 j k))=some i at h
    obtain ⟨j,hj,h'⟩:=Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,hlook⟩:=Option.bind_eq_some_iff.mp h'
    obtain ⟨f,hf,hkey⟩:=hA.get 4 j k i hlook
    simp [keyForm,ia hj,ib hk] at hkey
    simpa [instantiate,hkey] using hf
  | conj a b ia ib =>
    change (pnode A env a).bind (fun j=>(pnode A env b).bind (fun k=>node A 5 j k))=some i at h
    obtain ⟨j,hj,h'⟩:=Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,hlook⟩:=Option.bind_eq_some_iff.mp h'
    obtain ⟨f,hf,hkey⟩:=hA.get 5 j k i hlook
    simp [keyForm,ia hj,ib hk] at hkey
    simpa [instantiate,hkey] using hf
  | imp a b ia ib =>
    change (pnode A env a).bind (fun j=>(pnode A env b).bind (fun k=>node A 6 j k))=some i at h
    obtain ⟨j,hj,h'⟩:=Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,hlook⟩:=Option.bind_eq_some_iff.mp h'
    obtain ⟨f,hf,hkey⟩:=hA.get 6 j k i hlook
    simp [keyForm,ia hj,ib hk] at hkey
    simpa [instantiate,hkey] using hf
  | iff a b ia ib =>
    change (pnode A env a).bind (fun j=>(pnode A env b).bind (fun k=>node A 7 j k))=some i at h
    obtain ⟨j,hj,h'⟩:=Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,hlook⟩:=Option.bind_eq_some_iff.mp h'
    obtain ⟨f,hf,hkey⟩:=hA.get 7 j k i hlook
    simp [keyForm,ia hj,ib hk] at hkey
    simpa [instantiate,hkey] using hf

theorem lnode_bridge {A fs l i}
    (hA : ArenaRel A fs) (h : lnode A l=some i) :
    fs[i]?=some (lit l) := by
  change (node A 2 l.1 0).bind (fun j=>if l.2 then some j else node A 3 j 0)=some i at h
  obtain ⟨j,hj,hq⟩:=Option.bind_eq_some_iff.mp h
  obtain ⟨f,hf,hkey⟩:=hA.get 2 l.1 0 j hj
  simp [keyForm] at hkey
  subst f
  cases hb:l.2
  · simp [hb] at hq
    obtain ⟨g,hg,hkey'⟩:=hA.get 3 j 0 i hq
    simp [keyForm,hf] at hkey'
    simpa [lit,hb,hkey'] using hg
  · simp [hb] at hq
    subst i
    simpa [lit,hb] using hf

#print axioms pnode_bridge
#print axioms lnode_bridge

def nodeMeta (A : Arena) (op a b : Nat) : Option (Nat × Nat) :=
    if op<2 then some (1,0)
    else if op=2 then (if a=0 then none else some (2+Nat.log2 a,a))
    else if op=3 then do
      let s ← A.sz[a]?
      let v ← A.mv[a]?
      some (s+1,v)
    else if op≤7 then do
      let sa ← A.sz[a]?
      let sb ← A.sz[b]?
      let va ← A.mv[a]?
      let vb ← A.mv[b]?
      some (sa+sb+1,max va vb)
    else none

theorem pushNode_form (A : Arena) (cap op a b : Nat) :
    pushNode A cap op a b =
      (if A.ids.contains (op,a,b) then none else
        (nodeMeta A op a b).bind fun p=>
          if p.1>cap then none else
          some ⟨A.ids.insert (op,a,b) A.sz.size,A.sz.push p.1,A.mv.push p.2⟩) := by
  by_cases h0 : A.ids.contains (op,a,b)=true
  · simp [pushNode,h0]
  · by_cases hlt : op<2
    · simp [pushNode,nodeMeta,h0,hlt]
    · by_cases h2 : op=2
      · subst op
        by_cases ha:a=0 <;> simp [pushNode,nodeMeta,h0,ha]
      · by_cases h3 : op=3
        · subst op
          cases ha:A.sz[a]? <;> cases hv:A.mv[a]? <;> simp [pushNode,nodeMeta,h0,ha,hv]
        · by_cases h7 : op≤7
          · cases ha:A.sz[a]? <;> cases hb:A.sz[b]? <;> cases hv:A.mv[a]? <;> cases hw:A.mv[b]? <;> simp [pushNode,nodeMeta,h0,hlt,h2,h3,h7,ha,hb,hv,hw]
          · simp [pushNode,nodeMeta,h0,hlt,h2,h3,h7]

theorem mv_lookup {A fs} {i m : Nat}
    (hA : ArenaRel A fs) (hm : A.mv[i]?=some m) :
    ∃ f, fs[i]?=some f ∧ maxVar f=m := by
  rw [hA.mv i] at hm
  cases hf:fs[i]? with
  | none => simp [hf] at hm
  | some f => exact ⟨f,rfl,by simpa [hf] using hm⟩

theorem nodeMeta_sound {A fs op a b s m}
    (hA : ArenaRel A fs) (h : nodeMeta A op a b=some (s,m)) :
    ∃ f, keyForm fs op a b=some f ∧ maxVar f=m := by
  by_cases hlarge:op≥8
  · simp [nodeMeta, show ¬op<2 by omega, show op≠2 by omega, show op≠3 by omega, show ¬op≤7 by omega] at h
  · have hc : op=0∨op=1∨op=2∨op=3∨op=4∨op=5∨op=6∨op=7 := by omega
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · simp [nodeMeta] at h
      exact ⟨.bot,rfl,by simp [maxVar,h.2]⟩
    · simp [nodeMeta] at h
      exact ⟨.top,rfl,by simp [maxVar,h.2]⟩
    · simp [nodeMeta] at h
      exact ⟨.var a,rfl,by simp [maxVar,h.2.2]⟩
    · change (A.sz[a]?).bind (fun k=>(A.mv[a]?).bind (fun v=>some (k+1,v)))=some (s,m) at h
      obtain ⟨k,hk,h⟩:=Option.bind_eq_some_iff.mp h
      obtain ⟨v,hv,h⟩:=Option.bind_eq_some_iff.mp h
      simp at h
      obtain ⟨f,hf,hm⟩:=mv_lookup hA hv
      exact ⟨.neg f,by simp [keyForm,hf],by simpa [maxVar,h.2] using hm⟩
    all_goals
      change (A.sz[a]?).bind (fun k=>(A.sz[b]?).bind (fun l=>(A.mv[a]?).bind (fun v=>(A.mv[b]?).bind (fun w=>some (k+l+1,max v w)))))=some (s,m) at h
      obtain ⟨k,hk,h⟩:=Option.bind_eq_some_iff.mp h
      obtain ⟨l,hl,h⟩:=Option.bind_eq_some_iff.mp h
      obtain ⟨v,hv,h⟩:=Option.bind_eq_some_iff.mp h
      obtain ⟨w,hw,h⟩:=Option.bind_eq_some_iff.mp h
      simp at h
      obtain ⟨f,hf,hfm⟩:=mv_lookup hA hv
      obtain ⟨g,hg,hgm⟩:=mv_lookup hA hw
      first
      | (refine ⟨.disj f g,?_,?_⟩ <;> simp [keyForm,hf,hg,maxVar,hfm,hgm,h.2]; done)
      | (refine ⟨.conj f g,?_,?_⟩ <;> simp [keyForm,hf,hg,maxVar,hfm,hgm,h.2]; done)
      | (refine ⟨.imp f g,?_,?_⟩ <;> simp [keyForm,hf,hg,maxVar,hfm,hgm,h.2]; done)
      | (refine ⟨.iff f g,?_,?_⟩ <;> simp [keyForm,hf,hg,maxVar,hfm,hgm,h.2]; done)

theorem pushNode_preserves {A B fs cap op a b}
    (hA : ArenaRel A fs) (h : pushNode A cap op a b=some B) :
    ∃ f, keyForm fs op a b=some f ∧ ArenaRel B (fs.push f) := by
  rw [pushNode_form] at h
  split at h
  · contradiction
  · obtain ⟨⟨s,m⟩,hmeta,hEq⟩:=Option.bind_eq_some_iff.mp h
    split at hEq
    · contradiction
    · simp at hEq
      subst B
      obtain ⟨f,hf,hm⟩:=nodeMeta_sound hA hmeta
      refine ⟨f,hf,?_⟩
      constructor
      · simp [hA.size]
      · simp [hA.mvSize]
      · intro j
        change (A.mv.push m)[j]? = ((fs.push f)[j]?).map maxVar
        simp only [Array.getElem?_push]
        rw [hA.mvSize]
        by_cases hj:j=fs.size
        · simp [hj,hm]
        · simp [hj,hA.mv]
      · intro x y z i hi
        change (A.ids.insert (op,a,b) A.sz.size)[(x,y,z)]? = some i at hi
        rw [Std.HashMap.getElem?_insert] at hi
        by_cases he : (op,a,b)=(x,y,z)
        · have hk: ((op,a,b)==(x,y,z)) = true := by simp [he]
          simp [hk] at hi
          subst i
          have hf' : keyForm (fs.push f) op a b=some f := keyForm_mono hf
          have hf'' : (fs.push f)[A.sz.size]?=some f := by simp [hA.size]
          have heq : keyForm (fs.push f) x y z=some f := by
            have hx : op=x := congrArg Prod.fst he
            have hy : a=y := congrArg (fun k:Key=>k.2.1) he
            have hz : b=z := congrArg (fun k:Key=>k.2.2) he
            simpa [hx,hy,hz] using hf'
          exact ⟨f,hf'',heq⟩
        · have hk : ((op,a,b)==(x,y,z)) = false := by simpa using he
          simp [hk] at hi
          obtain ⟨g,hg,hkey⟩:=hA.get x y z i hi
          exact ⟨g,lookup_form_mono hg,keyForm_mono hkey⟩

#print axioms nodeMeta_sound
#print axioms pushNode_preserves

def arenaInvariant (s : MProd Arena Cursor) : Prop :=
  ∃ fs, ArenaRel s.1 fs

def readArenaStep (cap : Nat) (s : MProd Arena Cursor) :
    Option (ForInStep (MProd Arena Cursor)) := do
  let ⟨A,c⟩ := s
  let (op,r) ← readNat c
  let mut c:=r
  let mut a:=0
  let mut b:=0
  if op≥2 then
    let (x,r) ← readNat c
    a:=x;c:=r
  if op≥4 then
    let (x,r) ← readNat c
    b:=x;c:=r
  let B ← pushNode A cap op a b
  return .yield ⟨B,c⟩

theorem readArenaStep_ok {cap s t}
    (hs : arenaInvariant s)
    (h : readArenaStep cap s = some t) :
    arenaInvariant (match t with | .yield u | .done u => u) := by
  obtain ⟨A,c⟩:=s
  obtain ⟨fs,hA⟩:=hs
  unfold readArenaStep at h
  cases hr:readNat c with
  | none => simp [hr] at h
  | some p =>
    obtain ⟨op,r⟩:=p
    simp [hr] at h
    split at h
    · cases ha:readNat r with
      | none => simp [ha] at h
      | some ac =>
        obtain ⟨a,c'⟩:=ac
        simp [ha] at h
        split at h
        · cases hb:readNat c' with
          | none => simp [hb] at h
          | some bc =>
            obtain ⟨b,c''⟩:=bc
            simp [hb] at h
            cases hp:pushNode A cap op a b with
            | none => simp [hp] at h
            | some B =>
              simp [hp] at h
              subst t
              obtain ⟨f,_,hB⟩:=pushNode_preserves hA hp
              exact ⟨fs.push f,hB⟩
        · cases hp:pushNode A cap op a 0 with
          | none => simp [hp] at h
          | some B =>
            simp [hp] at h
            subst t
            obtain ⟨f,_,hB⟩:=pushNode_preserves hA hp
            exact ⟨fs.push f,hB⟩
    · have h4 : ¬op≥4 := by omega
      simp [h4] at h
      cases hp:pushNode A cap op 0 0 with
      | none => simp [hp] at h
      | some B =>
        simp [hp] at h
        subst t
        obtain ⟨f,_,hB⟩:=pushNode_preserves hA hp
        exact ⟨fs.push f,hB⟩

theorem forInListInv {α β : Type} (xs : List α) (f : α → β → Option (ForInStep β))
    (inv : β → Prop)
    (step : ∀ a s t, inv s → f a s = some t →
        inv (match t with | .yield u | .done u=>u))
    {s t} (hs:inv s) (h : forIn xs s f=some t) : inv t := by
  induction xs generalizing s with
  | nil => simpa using (by simpa using h : s=t) ▸ hs
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    change (f x s).bind (fun q=>match q with | .done b=>some b | .yield b=>forIn xs b f)=some t at h
    obtain ⟨q,hq,ht⟩:=Option.bind_eq_some_iff.mp h
    have hi:=step x s q hs hq
    cases q with
    | done b => simp at ht; subst t; exact hi
    | yield b => exact ih hi ht

theorem readArena_eq (cap : Nat) (c : Cursor) :
    readArena cap c = (readNat c).bind fun (count,r)=>
      if count>r.w.size-r.i-1 then none else
        (forIn [:count] (⟨({} : Arena),r⟩ : MProd Arena Cursor) (fun _ s=>readArenaStep cap s)).bind
          (fun s=>some (s.fst,s.snd)) := by
  unfold readArena readArenaStep
  cases hr:readNat c with
  | none => rfl
  | some p =>
    obtain ⟨count,r⟩:=p
    simp

theorem readArena_verified {cap c A r}
    (h : readArena cap c=some (A,r)) :
    ∃ fs, ArenaRel A fs := by
  rw [readArena_eq] at h
  obtain ⟨⟨count,c'⟩,hc,h⟩:=Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · contradiction
  · obtain ⟨s,hs,he⟩:=Option.bind_eq_some_iff.mp h
    have he' : s.fst=A ∧ s.snd=r := by simpa using he
    rw [Std.Range.forIn_eq_forIn_range'] at hs
    have hi := forInListInv _ _ arenaInvariant
      (fun _ s t hs hstep=>by cases t <;> exact readArenaStep_ok hs hstep)
      ⟨#[],empty_arena⟩ hs
    rw [←he'.1]
    exact hi

#print axioms readArenaStep_ok
#print axioms readArena_verified

def clauseStep (A : Arena) (l : Lit) (q : Nat) : Option (ForInStep Nat) := do
  let x ← lnode A l
  let z ← node A 4 x q
  some (.yield z)

theorem clauseStep_bridge {A fs l q f i}
    (hA : ArenaRel A fs) (hf : fs[q]?=some f)
    (h : clauseStep A l q=some (.yield i)) :
    fs[i]?=some (.disj (lit l) f) := by
  change (lnode A l).bind (fun x=>(node A 4 x q).bind (fun z=>some (ForInStep.yield z)))=some (ForInStep.yield i) at h
  obtain ⟨x,hx,h⟩:=Option.bind_eq_some_iff.mp h
  obtain ⟨z,hz,h⟩:=Option.bind_eq_some_iff.mp h
  simp at h
  subst z
  have hl := lnode_bridge hA hx
  obtain ⟨g,hg,hkey⟩:=hA.get 4 x q i hz
  simp [keyForm,hl,hf] at hkey
  simpa [hkey] using hg

def clauseLoop (A : Arena) (c : Array Lit) : Option Nat := do
  let q ← node A 0 0 0
  forIn c.reverse q (clauseStep A)

theorem foldClause_bridge {A fs} {xs : List Lit} {q : Nat} {f : Form} {i : Nat}
    (hA : ArenaRel A fs) (hf : fs[q]?=some f)
    (h : forIn xs q (clauseStep A)=some i) :
    fs[i]?=some (xs.foldl (fun a l=>.disj (lit l) a) f) := by
  induction xs generalizing q f with
  | nil => simp at h; subst i; exact hf
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    cases ht:clauseStep A x q with
    | none => simp [ht] at h
    | some t =>
      cases t with
      | done z =>
        unfold clauseStep at ht
        cases hl:lnode A x <;> simp [hl] at ht
        rename_i j
        cases hnode:node A 4 j q <;> simp [hnode] at ht
      | yield z =>
        simp [ht] at h
        exact ih (clauseStep_bridge hA hf ht) h

theorem clauseLoop_bridge {A fs c i}
    (hA : ArenaRel A fs) (h : clauseLoop A c=some i) :
    fs[i]?=some (clause c.toList) := by
  change (node A 0 0 0).bind (fun q=>forIn c.reverse q (clauseStep A))=some i at h
  obtain ⟨q,hq,h⟩:=Option.bind_eq_some_iff.mp h
  obtain ⟨f,hf,hk⟩:=hA.get 0 0 0 q hq
  simp [keyForm] at hk; subst f
  rw [←Array.forIn_toList,Array.toList_reverse] at h
  have hh:=foldClause_bridge hA hf h
  rw [List.foldl_reverse] at hh
  exact hh

def cnfStep (A : Arena) (c : Array Lit) (q : Nat) : Option (ForInStep Nat) := do
  let j ← clauseLoop A c
  let z ← node A 5 j q
  some (.yield z)

theorem cnfStep_bridge {A fs c q f i}
    (hA : ArenaRel A fs) (hf : fs[q]?=some f)
    (h : cnfStep A c q=some (.yield i)) :
    fs[i]?=some (.conj (clause c.toList) f) := by
  change (clauseLoop A c).bind (fun x=>(node A 5 x q).bind (fun z=>some (ForInStep.yield z)))=some (ForInStep.yield i) at h
  obtain ⟨x,hx,h⟩:=Option.bind_eq_some_iff.mp h
  obtain ⟨z,hz,h⟩:=Option.bind_eq_some_iff.mp h
  simp at h
  subst z
  have hl := clauseLoop_bridge hA hx
  obtain ⟨g,hg,hkey⟩:=hA.get 5 x q i hz
  simp [keyForm,hl,hf] at hkey
  simpa [hkey] using hg

theorem foldCnf_bridge {A fs} {xs : List (Array Lit)} {q : Nat} {f : Form} {i : Nat}
    (hA : ArenaRel A fs) (hf : fs[q]?=some f)
    (h : forIn xs q (cnfStep A)=some i) :
    fs[i]?=some (xs.foldl (fun a c=>.conj (clause c.toList) a) f) := by
  induction xs generalizing q f with
  | nil => simp at h; subst i; exact hf
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    cases ht:cnfStep A x q with
    | none => simp [ht] at h
    | some t =>
      cases t with
      | done z =>
        unfold cnfStep at ht
        cases hl:clauseLoop A x <;> simp [hl] at ht
        rename_i j
        cases hnode:node A 5 j q <;> simp [hnode] at ht
      | yield z =>
        simp [ht] at h
        exact ih (cnfStep_bridge hA hf ht) h

theorem target_eq (A : Arena) (C : Array (Array Lit)) :
    target A C = (node A 1 0 0).bind fun f=>
      (forIn C.reverse f (cnfStep A)).bind (fun i=>node A 3 i 0) := by
  unfold target cnfStep clauseLoop clauseStep
  simp [Option.bind_assoc]

theorem target_bridge {A fs C i}
    (hA : ArenaRel A fs) (h : target A C=some i) :
    fs[i]?=some (.neg (cnf (C.toList.map Array.toList))) := by
  rw [target_eq] at h
  obtain ⟨q,hq,h⟩:=Option.bind_eq_some_iff.mp h
  obtain ⟨z,hz,h⟩:=Option.bind_eq_some_iff.mp h
  obtain ⟨f,hf,hkey⟩:=hA.get 1 0 0 q hq
  simp [keyForm] at hkey; subst f
  rw [←Array.forIn_toList,Array.toList_reverse] at hz
  have hh:=foldCnf_bridge hA hf hz
  rw [List.foldl_reverse] at hh
  have hh' : fs[z]?=some (cnf (C.toList.map Array.toList)) := by simpa [cnf,List.foldr_map] using hh
  obtain ⟨g,hg,hkey'⟩:=hA.get 3 z 0 i h
  simp [keyForm,hh'] at hkey'
  simpa [hkey'] using hg

#print axioms clauseLoop_bridge
#print axioms target_bridge

/-- Actual proof-line index relation: every previous physical line ID has
    the same ghost expanded formula at the same decoded line index. -/
structure LinesRel (fs : Array Form) (ls : Array Nat) (db : List Form) : Prop where
  size : ls.size = db.length
  get : ∀ j i : Nat, ls[j]?=some i →
    ∃ f, fs[i]?=some f ∧ db[j]?=some f

theorem lines_empty (fs : Array Form) : LinesRel fs #[] [] := by
  constructor
  · rfl
  · intro j i h; simp at h

theorem lines_push {fs ls db i f}
    (h : LinesRel fs ls db) (hf : fs[i]?=some f) :
    LinesRel fs (ls.push i) (db++[f]) := by
  constructor
  · simp [h.size]
  · intro j k hk
    by_cases hj:j=ls.size
    · rw [Array.getElem?_push,if_pos hj] at hk; simp at hk
      subst k
      refine ⟨f,hf,?_⟩
      simp [hj,h.size]
    · rw [Array.getElem?_push,if_neg hj] at hk
      obtain ⟨g,hg,hd⟩:=h.get j k hk
      refine ⟨g,hg,?_⟩
      have hlt := (List.getElem?_eq_some_iff.mp hd).1
      rw [List.getElem?_append_left hlt]
      exact hd

def chosenEnv (fs : Array Form) (env : Array Nat) (j : Nat) : Form :=
  ((env[j]?).bind (fun i=>fs[i]?)).getD .bot

theorem chosenEnv_ok {A fs env} (hA : ArenaRel A fs)
    (hv : ∀ j i : Nat, env[j]?=some i → ∃ m,A.mv[i]?=some m) :
    EnvRel fs env (chosenEnv fs env) := by
  intro j i hj
  obtain ⟨m,hm⟩:=hv j i hj
  obtain ⟨f,hf,_⟩:=mv_lookup hA hm
  simp [chosenEnv,hj,hf]

def premStep (A : Arena) (ls env : Array Nat) (pair : Pat × Nat) (_ : Unit) :
    Option (ForInStep Unit) := do
  let old ← ls[pair.2]?
  let expect ← pnode A env pair.1
  if old != expect then none else some (.yield ())

theorem premStep_verified {A ls env x t}
    (h : premStep A ls env x ()=some t) :
    ∃ id, ls[x.2]?=some id ∧ pnode A env x.1=some id := by
  unfold premStep at h
  cases hl:ls[x.2]? with
  | none => simp [hl] at h
  | some j =>
    cases hp:pnode A env x.1 with
    | none => simp [hl,hp] at h
    | some k =>
      simp [hl,hp] at h
      exact ⟨j,rfl,by simp [h.1]⟩

theorem premLoop_verified {A ls env} {pairs : List (Pat × Nat)}
    (h : forIn pairs () (premStep A ls env)=some ()) :
    ∀ x∈pairs, ∃ id, ls[x.2]?=some id ∧ pnode A env x.1=some id := by
  induction pairs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    cases ht:premStep A ls env x () with
    | none => simp [ht] at h
    | some t =>
      have hx := premStep_verified ht
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hm
      · exact hx
      · cases t with
        | yield u => cases u; simp [ht] at h; exact ih h y hm
        | done u =>
          unfold premStep at ht
          cases hl:ls[x.2]? <;> cases hp:pnode A env x.1 <;> simp [hl,hp] at ht

theorem zip_cover {α β : Type} (ps : List α) (js : List β)
    (h : ps.length=js.length) (p : α) (hp : p∈ps) :
    ∃ j, (p,j)∈ps.zip js := by
  induction ps generalizing js with
  | nil => simp at hp
  | cons q qs ih =>
    cases js with
    | nil => simp at h
    | cons j js =>
      simp at h
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨j,by simp⟩
      · obtain ⟨k,hk⟩:=ih js h hp
        exact ⟨k,by simp [hk]⟩

/-- One actual accepted inference line: exact premise-loop literal IDs,
    true numbered rule lookup, actual max-variable metadata, and exact
    conclusion pnode build yield an ordinary derivation and appended line map. -/
theorem native_inference_bridge {base n db A fs ls env} {prem : Array Nat} {k r : Nat}
    (hA : ArenaRel A fs) (hL : LinesRel fs ls db)
    (hD : Derives base n db)
    (hr : r<rules.size)
    (hsize : (rules[r]).2.1.length=prem.toList.length)
    (henv : ∀ j i : Nat, env[j]?=some i → ∃ m,A.mv[i]?=some m)
    (hPrem : forIn ((rules[r]).2.1.zip prem.toList) () (premStep A ls env)=some ())
    (hOut : pnode A env (rules[r]).2.2=some k)
    {m : Nat} (hmeta : A.mv[k]?=some m) (hm : m≤n) :
    ∃ f, fs[k]?=some f ∧ Derives base n (db++[f]) ∧ LinesRel fs (ls.push k) (db++[f]) := by
  let ef:=chosenEnv fs env
  have he : EnvRel fs env ef := chosenEnv_ok hA henv
  have hf := pnode_bridge hA he hOut
  have hm' : maxVar (instantiate ef (rules[r]).2.2)=m := by
    have h1:=hA.mv k
    rw [hmeta,hf] at h1
    simpa using h1.symm
  refine ⟨_,hf,Derives.rule hD r hr ef (by omega) ?_,lines_push hL hf⟩
  intro p hp
  obtain ⟨j,hj⟩:=zip_cover (rules[r]).2.1 prem.toList hsize p hp
  obtain ⟨id,hl,hi⟩:=premLoop_verified hPrem (p,j) hj
  have hpf:=pnode_bridge hA he hi
  obtain ⟨g,hg,hd⟩:=hL.get j id hl
  rw [hpf] at hg
  have hEq : instantiate ef p=g := Option.some.inj hg
  rw [hEq]
  exact List.mem_of_getElem? hd

/-- Exact accepted extension gate is an actual ordinary extension record. -/
theorem native_extension_bridge {base n db A fs ls k zf af bf gate z}
    {a b : Lit}
    (hA : ArenaRel A fs) (hL : LinesRel fs ls db)
    (hD : Derives base n db) (hz : z=n+1) (ha : a.1≤n) (hb : b.1≤n)
    (hv : node A 2 z 0=some zf)
    (hla : lnode A a=some af) (hlb : lnode A b=some bf)
    (hg : node A 5 af bf=some gate)
    (hk : node A 7 zf gate=some k) :
    fs[k]?=some (extForm z a b) ∧
    Derives base z (db++[extForm z a b]) ∧
    LinesRel fs (ls.push k) (db++[extForm z a b]) := by
  obtain ⟨v,hv',hvkey⟩:=hA.get 2 z 0 zf hv
  simp [keyForm] at hvkey
  subst v
  have hla':=lnode_bridge hA hla
  have hlb':=lnode_bridge hA hlb
  obtain ⟨g,hg',hgkey⟩:=hA.get 5 af bf gate hg
  simp [keyForm,hla',hlb'] at hgkey
  subst g
  obtain ⟨f,hf,hkey⟩:=hA.get 7 zf gate k hk
  simp [keyForm,hv',hg'] at hkey
  subst f
  refine ⟨hf,?_,lines_push hL hf⟩
  rw [hz]
  exact Derives.extension hD a b ha hb

#print axioms premLoop_verified
#print axioms native_inference_bridge
#print axioms native_extension_bridge

/-- Terminal byte-checker ID maps to the exact decoded literal raw CNF
    negation. The checker-loop preservation and raw width hypotheses must
    still be supplied to invoke this theorem on checkEF. -/
theorem native_terminal_sound {A fs C ls db base n tgt} {endLine : Nat}
    (hA : ArenaRel A fs) (hL : LinesRel fs ls db) (hD : Derives base n db)
    (hTarget : target A C=some tgt)
    (hEnd : ls[endLine]?=some tgt)
    (hBound : maxVar (cnf (C.toList.map Array.toList))≤base)
    (v : Nat → Bool) :
    ¬ SatCNF v (C.toList.map Array.toList) := by
  have hf:=target_bridge hA hTarget
  obtain ⟨f,hff,hdb⟩:=hL.get endLine tgt hEnd
  rw [hf] at hff
  have he := Option.some.inj hff
  rw [←he] at hdb
  exact literal_refutation_sound hD hBound (List.mem_of_getElem? hdb) v

#print axioms native_terminal_sound
end EFNative2545
