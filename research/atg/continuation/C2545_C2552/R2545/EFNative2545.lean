import Std
namespace EFNative2545

inductive Form where
| bot | top | var (n : Nat) | neg (a : Form)
| disj (a b : Form) | conj (a b : Form) | imp (a b : Form) | iff (a b : Form)
deriving Repr, DecidableEq

def ev (v : Nat → Bool) : Form → Bool
| .bot => false | .top => true | .var n => v n
| .neg a => !ev v a
| .disj a b => ev v a || ev v b
| .conj a b => ev v a && ev v b
| .imp a b => !ev v a || ev v b
| .iff a b => ev v a == ev v b

def maxVar : Form → Nat
| .bot | .top => 0 | .var n => n
| .neg a => maxVar a
| .disj a b | .conj a b | .imp a b | .iff a b => max (maxVar a) (maxVar b)

abbrev Lit := Nat × Bool
def lit (l : Lit) : Form := if l.2 then .var l.1 else .neg (.var l.1)

-- Rule schemata expressed by separate metavariable syntax, indices P,Q,X,Y,Z
-- in alphabetical order as in D2538's vars_rule. Each rule stores only used slots.
inductive Pat where
| bot | top | slot (j : Nat) | neg (a : Pat)
| disj (a b : Pat) | conj (a b : Pat) | imp (a b : Pat) | iff (a b : Pat)
deriving Repr
open Pat in
def rules : Array (Nat × List Pat × Pat) := #[
(1,[],imp (slot 0) (slot 0)),
(2,[],imp (conj (slot 0) (slot 1)) (slot 0)),
(2,[],imp (conj (slot 0) (slot 1)) (slot 1)),
(2,[],imp (slot 0) (disj (slot 0) (slot 1))),
(2,[],imp (slot 1) (disj (slot 0) (slot 1))),
(1,[],imp bot (slot 0)),
(3,[imp (slot 0) (slot 1),imp (slot 1) (slot 2)],imp (slot 0) (slot 2)),
(3,[imp (slot 0) (slot 2),imp (slot 1) (slot 2)],imp (disj (slot 0) (slot 1)) (slot 2)),
(2,[slot 0,imp (slot 0) (slot 1)],slot 1),
(2,[slot 1],imp (slot 0) (slot 1)),
(3,[imp (slot 1) (disj (slot 0) (slot 2)),imp (slot 1) (disj (neg (slot 0)) (slot 2))],imp (slot 1) (slot 2)),
(1,[],disj (slot 0) (neg (slot 0))),
(1,[],imp (neg (neg (slot 0))) (slot 0)),
(3,[iff (slot 2) (conj (slot 0) (slot 1))],disj (neg (slot 2)) (disj (slot 0) bot)),
(3,[iff (slot 2) (conj (slot 0) (slot 1))],disj (neg (slot 2)) (disj (slot 1) bot)),
(3,[iff (slot 2) (conj (slot 0) (slot 1))],disj (slot 2) (disj (neg (slot 0)) (disj (neg (slot 1)) bot))),
(1,[imp (slot 0) bot],neg (slot 0)),
(1,[],imp (slot 0) (neg (neg (slot 0)))),
(2,[],imp (slot 0) (imp (slot 1) (slot 0))),
(3,[],imp (imp (slot 0) (imp (slot 1) (slot 2))) (imp (imp (slot 0) (slot 1)) (imp (slot 0) (slot 2)))),
(2,[],imp (imp (neg (slot 1)) (neg (slot 0))) (imp (slot 0) (slot 1))),
(2,[],imp (disj (slot 0) (slot 1)) (imp (neg (slot 0)) (slot 1))),
(2,[],imp (imp (neg (slot 0)) (slot 1)) (disj (slot 0) (slot 1))),
(2,[],imp (conj (slot 0) (slot 1)) (neg (imp (slot 0) (neg (slot 1))))),
(2,[],imp (neg (imp (slot 0) (neg (slot 1)))) (conj (slot 0) (slot 1))),
(2,[],imp (iff (slot 0) (slot 1)) (conj (imp (slot 0) (slot 1)) (imp (slot 1) (slot 0)))),
(2,[],imp (conj (imp (slot 0) (slot 1)) (imp (slot 1) (slot 0))) (iff (slot 0) (slot 1))),
(1,[],imp top (imp (slot 0) (slot 0))),
(1,[],imp (imp (slot 0) (slot 0)) top),
(1,[],imp bot (neg (imp (slot 0) (slot 0)))),
(1,[],imp (neg (imp (slot 0) (slot 0))) bot)
]

def instantiate (env : Nat → Form) : Pat → Form
| .bot => .bot | .top => .top | .slot j => env j
| .neg a => .neg (instantiate env a)
| .disj a b => .disj (instantiate env a) (instantiate env b)
| .conj a b => .conj (instantiate env a) (instantiate env b)
| .imp a b => .imp (instantiate env a) (instantiate env b)
| .iff a b => .iff (instantiate env a) (instantiate env b)

def pval (env : Nat → Bool) : Pat → Bool
| .bot => false | .top => true | .slot j => env j
| .neg a => !pval env a
| .disj a b => pval env a || pval env b
| .conj a b => pval env a && pval env b
| .imp a b => !pval env a || pval env b
| .iff a b => pval env a == pval env b

theorem ev_instantiate (v : Nat → Bool) (env : Nat → Form) (p : Pat) :
    ev v (instantiate env p) = pval (fun j=>ev v (env j)) p := by
  induction p <;> simp_all [instantiate,ev,pval]

-- Check all substitution schemas for arbitrary Boolean environments.
theorem rules_sound (r : Nat) (h : r < rules.size) (v : Nat → Bool) :
    let (_,ps,c) := rules[r]
    (∀ p ∈ ps,pval v p=true) → pval v c=true := by
  have hr : r < 31 := h
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14 ∨ r = 15 ∨ r = 16 ∨ r = 17 ∨ r = 18 ∨ r = 19 ∨ r = 20 ∨ r = 21 ∨ r = 22 ∨ r = 23 ∨ r = 24 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 ∨ r = 29 ∨ r = 30 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rules,pval] <;> cases h0:v 0 <;> cases h1:v 1 <;> cases h2:v 2 <;> simp_all


theorem schema_sound (r : Nat) (h : r < rules.size) (v : Nat → Bool) (env : Nat → Form) :
    let (_,ps,c) := rules[r]
    (∀ p ∈ ps,ev v (instantiate env p)=true) → ev v (instantiate env c)=true := by
  have h0:=rules_sound r h (fun j=>ev v (env j))
  generalize he: rules[r] = rule at *
  obtain ⟨k,ps,c⟩:=rule
  simpa only [ev_instantiate] using h0

theorem old_eval {n : Nat} {v w : Nat → Bool} (f : Form)
    (hb : maxVar f ≤ n) (he : ∀ j≤n, w j=v j) :
    ev w f = ev v f := by
  induction f with
  | bot => rfl
  | top => rfl
  | var j => exact he j hb
  | neg a ih => simp [ev,ih hb]
  | disj a b ia ib =>
    simp only [ev,ia (Nat.le_trans (Nat.le_max_left ..) hb),ib (Nat.le_trans (Nat.le_max_right ..) hb)]
  | conj a b ia ib =>
    simp only [ev,ia (Nat.le_trans (Nat.le_max_left ..) hb),ib (Nat.le_trans (Nat.le_max_right ..) hb)]
  | imp a b ia ib =>
    simp only [ev,ia (Nat.le_trans (Nat.le_max_left ..) hb),ib (Nat.le_trans (Nat.le_max_right ..) hb)]
  | iff a b ia ib =>
    simp only [ev,ia (Nat.le_trans (Nat.le_max_left ..) hb),ib (Nat.le_trans (Nat.le_max_right ..) hb)]

def extForm (z : Nat) (a b : Lit) : Form :=
    .iff (.var z) (.conj (lit a) (lit b))
def update (v : Nat → Bool) (z : Nat) (a b : Lit) : Nat → Bool :=
    fun j => if j=z then ev v (lit a) && ev v (lit b) else v j

theorem lit_bound (l : Lit) : maxVar (lit l)=l.1 := by
  cases l with | mk j b => cases b <;> rfl

theorem extension_sound {n : Nat} (v : Nat → Bool) (a b : Lit)
    (ha : a.1 ≤ n) (hb : b.1 ≤ n) :
    let w:=update v (n+1) a b
    (∀ j≤n,w j=v j) ∧ ev w (extForm (n+1) a b)=true := by
  have he : ∀ j≤n, update v (n+1) a b j=v j := by
    intro j hj
    have hn:j≠n+1 := by omega
    simp [update,hn]
  have hl := old_eval (lit a) (by simpa [lit_bound] using ha) he
  have hr := old_eval (lit b) (by simpa [lit_bound] using hb) he
  exact ⟨he,by simp [extForm,ev,hl,hr,update]⟩

def clause (c : List Lit) : Form :=
  c.foldr (fun l d=>.disj (lit l) d) .bot
def cnf (cs : List (List Lit)) : Form :=
  cs.foldr (fun c d=>.conj (clause c) d) .top

-- Decoded ordinary formula-line relation with literal rule numbers
-- and each prior proof formula supplied by actual previous-line membership.
inductive Derives (base : Nat) : Nat → List Form → Prop
| empty : Derives base base []
| rule {n db} (hD : Derives base n db) (r : Nat) (hr : r<rules.size)
    (env : Nat → Form)
    (hBound : maxVar (instantiate env (rules[r]).2.2) ≤ n)
    (hPrem : ∀ p ∈ (rules[r]).2.1, instantiate env p ∈ db) :
    Derives base n (db ++ [instantiate env (rules[r]).2.2])
| extension {n db} (hD : Derives base n db) (a b : Lit) (ha : a.1≤n) (hb : b.1≤n) :
    Derives base (n+1) (db ++ [extForm (n+1) a b])

-- The proof only assumes decoded lines admitted by this concrete relation,
-- not arbitrary soundness hypotheses.
theorem derivation_preserves {base n db} (h : Derives base n db) :
    (∀ f∈db,maxVar f≤n) ∧
    base≤n ∧ ∀ v : Nat → Bool, ∃ w : Nat → Bool,
      (∀ j≤base,w j=v j) ∧ (∀ f∈db,ev w f=true) := by
  induction h with
  | empty => exact ⟨by simp,by omega,fun v=>⟨v,by simp,by simp⟩⟩
  | rule hD r hr env hBound hPrem ih =>
    obtain ⟨hB,hBase,hV⟩:=ih
    refine ⟨?_,?_,?_⟩
    · intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · exact hB f hf
      · simp at hf; simpa [hf] using hBound
    · omega
    · intro v
      obtain ⟨w,he,hw⟩:=hV v
      refine ⟨w,he,?_⟩
      intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · exact hw f hf
      · simp at hf
        rw [hf]
        have hS:=schema_sound r hr w env
        exact hS (fun p hp=>hw _ (hPrem p hp))
  | extension hD a b ha hb ih =>
    obtain ⟨hB,hBase,hV⟩:=ih
    rename_i n db
    refine ⟨?_,?_,?_⟩
    · intro f hf
      rcases List.mem_append.mp hf with hf|hf
      · exact Nat.le_trans (hB f hf) (by omega)
      · simp at hf
        rw [hf]
        simp [extForm,maxVar,lit_bound]
        omega
    · omega
    · intro v
      obtain ⟨w,he,hw⟩:=hV v
      obtain ⟨hOld,hNew⟩:=extension_sound w a b ha hb
      refine ⟨update w (n+1) a b,?_,?_⟩
      · intro j hj
        exact (hOld j (by omega)).trans (he j hj)
      · intro f hf
        rcases List.mem_append.mp hf with hf|hf
        · exact (old_eval f (hB f hf) hOld).trans (hw f hf)
        · simp at hf; simpa [hf] using hNew


theorem derivation_target_sound {base n db F} (h : Derives base n db)
    (hF : maxVar F ≤ base) (hp : Form.neg F ∈ db) (v : Nat → Bool) :
    ev v F=false := by
  obtain ⟨_,_,hV⟩:=derivation_preserves h
  obtain ⟨w,hEq,hTrue⟩:=hV v
  have h1:=hTrue _ hp
  change (!ev w F)=true at h1
  rw [old_eval F hF hEq] at h1
  simpa using h1

def SatClause (v : Nat → Bool) (c : List Lit) : Prop :=
  ∃ l∈c,v l.1=l.2
def SatCNF (v : Nat → Bool) (cs : List (List Lit)) : Prop :=
  ∀ c∈cs, SatClause v c

theorem lit_eval (v : Nat → Bool) (l : Lit) :
    ev v (lit l)=true ↔ v l.1=l.2 := by
  cases l with | mk j b =>
    cases b <;> simp [lit,ev]

theorem clause_eval (v : Nat → Bool) (c : List Lit) :
    ev v (clause c)=true ↔ SatClause v c := by
  induction c with
  | nil => simp [clause,ev,SatClause]
  | cons a c ih =>
    simp only [clause,List.foldr_cons,ev,Bool.or_eq_true]
    change ev v (lit a)=true ∨ ev v (clause c)=true ↔ SatClause v (a::c)
    rw [lit_eval,ih]
    constructor
    · rintro (h|h)
      · exact ⟨a,by simp,h⟩
      · obtain ⟨l,hl,hv⟩:=h
        exact ⟨l,by simp [hl],hv⟩
    · rintro ⟨l,hl,hv⟩
      rcases List.mem_cons.mp hl with rfl|hm
      · exact Or.inl hv
      · exact Or.inr ⟨l,hm,hv⟩

theorem cnf_eval (v : Nat → Bool) (cs : List (List Lit)) :
    ev v (cnf cs)=true ↔ SatCNF v cs := by
  induction cs with
  | nil => simp [cnf,ev,SatCNF]
  | cons a cs ih =>
    simp only [cnf,List.foldr_cons,ev,Bool.and_eq_true]
    change ev v (clause a)=true ∧ ev v (cnf cs)=true ↔ SatCNF v (a::cs)
    rw [clause_eval,ih]
    constructor
    · rintro ⟨h1,h2⟩ c hc
      rcases List.mem_cons.mp hc with rfl|hm
      · exact h1
      · exact h2 c hm
    · intro h
      exact ⟨h a (by simp),fun c hc=>h c (by simp [hc])⟩

theorem literal_refutation_sound {base n db cs}
    (h : Derives base n db) (bound : maxVar (cnf cs) ≤ base)
    (hp : Form.neg (cnf cs) ∈ db) (v : Nat → Bool) :
    ¬ SatCNF v cs := by
  intro hs
  have htrue:ev v (cnf cs)=true := (cnf_eval v cs).2 hs
  rw [derivation_target_sound h bound hp v] at htrue
  contradiction

#print axioms clause_eval
#print axioms cnf_eval
#print axioms literal_refutation_sound
#print axioms rules_sound
#print axioms schema_sound
#print axioms extension_sound
#print axioms derivation_preserves
#print axioms derivation_target_sound

-- Executable decoded verifier with exact previous-line pointers.
def premOK (db : List Form) (env : Nat → Form) : List Pat → List Nat → Bool
| [],[] => true
| p::ps,j::js => db[j]? == some (instantiate env p) && premOK db env ps js
| _,_ => false

theorem premOK_mem {db env ps js} (h : premOK db env ps js = true) :
    ∀ p∈ps, instantiate env p∈db := by
  induction ps generalizing js with
  | nil => simp
  | cons p ps ih =>
    cases js with
    | nil => simp [premOK] at h
    | cons j js =>
      simp [premOK] at h
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hm
      · exact List.mem_of_getElem? h.1
      · exact ih h.2 q hm

inductive DLine where
| inference (r : Nat) (pointers : List Nat) (env : Array Form) (out : Form)
| extension (z : Nat) (a b : Lit) (out : Form)

abbrev DState := Nat × List Form

def stepD (state : DState) (line : DLine) : Option DState := do
  let (n,db) := state
  match line with
  | .inference r js env out =>
    let (k,ps,p) ← rules[r]?
    let e := fun j=>env[j]?.getD .bot
    if env.size==k && env.all (fun f=>maxVar f≤n) &&
      premOK db e ps js && out==instantiate e p && maxVar out≤n then
      some (n,db++[out])
    else none
  | .extension z a b out =>
    if z==n+1 && a.1>0 && b.1>0 && a.1≤n && b.1≤n &&
      out==extForm z a b then some (z,db++[out]) else none

theorem stepD_preserves {base s t line} (h : stepD s line = some t)
    (old : Derives base s.1 s.2) : Derives base t.1 t.2 := by
  obtain ⟨n,db⟩:=s
  cases line with
  | extension z a b out =>
    simp [stepD] at h
    obtain ⟨⟨⟨⟨⟨⟨hz,_⟩,_⟩,ha⟩,hb⟩,he⟩,hs⟩:=h
    subst z
    subst out
    subst t
    exact Derives.extension old a b ha hb
  | inference r js env out =>
    simp only [stepD] at h
    cases hr:rules[r]? with
    | none => simp [hr] at h
    | some rule =>
      obtain ⟨k,ps,p⟩:=rule
      simp [hr] at h
      obtain ⟨⟨⟨⟨_,hp⟩,ho⟩,hb⟩,hs⟩:=h
      subst t
      subst out
      have hrb:r<rules.size := (Array.getElem?_eq_some_iff.mp hr).1
      have hrEq : rules[r]= (k,ps,p) := (Array.getElem?_eq_some_iff.mp hr).2
      have hbound : maxVar (instantiate (fun j=>env[j]?.getD .bot) (rules[r]).2.2) ≤ n := by simpa [hrEq] using hb
      have hpre : ∀ q∈(rules[r]).2.1, instantiate (fun j=>env[j]?.getD .bot) q∈db := by simpa [hrEq] using premOK_mem hp
      have step := Derives.rule old r hrb (fun j=>env[j]?.getD .bot) hbound hpre
      simpa [hrEq] using step

def runD (s : DState) : List DLine → Option DState
| [] => some s
| r::rs => (stepD s r).bind (fun t=>runD t rs)

theorem runD_preserves {base s t rs} (h : runD s rs = some t)
    (old : Derives base s.1 s.2) : Derives base t.1 t.2 := by
  induction rs generalizing s with
  | nil => simp [runD] at h;subst t;exact old
  | cons r rs ih =>
    simp only [runD] at h
    cases hs:stepD s r with
    | none => simp [hs] at h
    | some u =>
      simp [hs] at h
      exact ih h (stepD_preserves hs old)

theorem checked_decoded_refutation {base t rs cs} {i : Nat}
    (h : runD (base,[]) rs = some t)
    (bound : maxVar (cnf cs) ≤ base)
    (hp : t.2[i]?=some (.neg (cnf cs))) (v : Nat → Bool) :
    ¬SatCNF v cs :=
  literal_refutation_sound (runD_preserves h Derives.empty) bound
    (List.mem_of_getElem? hp) v

#print axioms stepD_preserves
#print axioms runD_preserves
#print axioms checked_decoded_refutation

-- Efficient independent byte parser. Each physical byte is one bit.
structure Cursor where
  w : ByteArray
  i : Nat := 0

def bit (c : Cursor) : Option (Bool × Cursor) := do
  if c.i+1≥c.w.size then none else
  let b:=c.w[c.i]!
  if b>1 then none else some (b==1,{c with i:=c.i+1})

def readNat (c : Cursor) : Option (Nat × Cursor) := do
  let mut c:=c
  let mut k:=0
  for _ in [:c.w.size-c.i] do
    let (b,r) ← bit c
    c:=r
    if b then k:=k+1 else break
  if k>c.w.size-c.i-1 then none else
  let mut x:=0
  let mut last:=false
  let mut pow:=1
  for _ in [:k] do
    let (b,r) ← bit c
    c:=r
    if b then x:=x+pow
    last:=b
    pow:=2*pow
  if k>0 && !last then none else some (x,c)

def readLit (c : Cursor) : Option (Lit × Cursor) := do
  let (n,c) ← readNat c
  if n=0 then none else
  let (b,c) ← bit c
  some ((n,b),c)

def manyNat (n : Nat) (c : Cursor) : Option (Array Nat × Cursor) := do
  if n>c.w.size-c.i-1 then none else
  let mut c:=c
  let mut a:=#[]
  for _ in [:n] do
    let (j,r) ← readNat c
    c:=r
    a:=a.push j
  some (a,c)

abbrev Key := Nat × Nat × Nat
structure Arena where
  ids : Std.HashMap Key Nat := {}
  sz : Array Nat := #[]
  mv : Array Nat := #[]

def node (A : Arena) (op a b : Nat) : Option Nat := A.ids[(op,a,b)]?

def pushNode (A : Arena) (cap op a b : Nat) : Option Arena := do
  if A.ids.contains (op,a,b) then none else
  let (size,mv) ←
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
  if size>cap then none else
  some ⟨A.ids.insert (op,a,b) A.sz.size,A.sz.push size,A.mv.push mv⟩

def readArena (cap : Nat) (c : Cursor) : Option (Arena × Cursor) := do
  let (count,r) ← readNat c
  if count>r.w.size-r.i-1 then none else
  let mut c:=r
  let mut A : Arena:={}
  for _ in [:count] do
    let (op,r) ← readNat c
    c:=r
    let mut a:=0
    let mut b:=0
    if op≥2 then
      let (x,r) ← readNat c
      a:=x;c:=r
    if op≥4 then
      let (x,r) ← readNat c
      b:=x;c:=r
    A ← pushNode A cap op a b
  some (A,c)

def pnode (A : Arena) (env : Array Nat) : Pat → Option Nat
| .bot => node A 0 0 0 | .top => node A 1 0 0 | .slot j => env[j]?
| .neg a => do node A 3 (←pnode A env a) 0
| .disj a b => do node A 4 (←pnode A env a) (←pnode A env b)
| .conj a b => do node A 5 (←pnode A env a) (←pnode A env b)
| .imp a b => do node A 6 (←pnode A env a) (←pnode A env b)
| .iff a b => do node A 7 (←pnode A env a) (←pnode A env b)

def lnode (A : Arena) (l : Lit) : Option Nat := do
  let q ← node A 2 l.1 0
  if l.2 then some q else node A 3 q 0

def sortedClause (c : Array Lit) : Array Lit :=
    (c.toList.mergeSort (fun x y =>
      if x.2  !=  y.2 then !x.2
      else if x.2 then x.1≤y.1 else y.1≤x.1)).eraseDups.toArray

def parseRaw (w : ByteArray) : Option (Array (Array Lit) × Nat) := do
  if w.size=0 || w[w.size-1]!  !=  1 || (w.size-1)%3 != 0 then none else
  let mut ts:=#[]
  for i in [:((w.size-1)/3)] do
    let a:=w[3*i]!;let b:=w[3*i+1]!;let c:=w[3*i+2]!
    if max a (max b c)>1 then return ← none
    ts:=ts.push (4*a.toNat+2*b.toNat+c.toNat)
  let mut cnf:=#[]
  let mut i:=0
  let mut n:=0
  for _ in [:ts.size] do
    if i=ts.size then break
    if ts[i]!  !=  0 then return ← none
    i:=i+1
    let mut cl:=#[]
    let mut closed:=false
    for _ in [:ts.size-i] do
      if i≥ts.size then return ← none
      let s:=ts[i]!;i:=i+1
      if s=1 then closed:=true;break
      if s != 2 && s != 3 then return ← none
      let mut name:=0
      for _ in [:ts.size-i] do
        if i<ts.size && ts[i]! == 4 then name:=name+1;i:=i+1 else break
      if name=0 || i≥ts.size || ts[i]!  !=  5 then return ← none
      i:=i+1
      n:=max n name
      cl:=cl.push (name,s==2)
    if !closed then return ← none
    cnf:=cnf.push (sortedClause cl)
  some (cnf,n)

def target (A : Arena) (cnf : Array (Array Lit)) : Option Nat := do
  let mut f ← node A 1 0 0
  for C in cnf.reverse do
    let mut q ← node A 0 0 0
    for l in C.reverse do
      q ← node A 4 (←lnode A l) q
    f ← node A 5 q f
  node A 3 f 0

def checkEF (raw proof : ByteArray) : Option (Nat × Nat × Nat × Nat) := do
  if proof.size=0 || proof[proof.size-1]!  !=  1 then none else
  let cap:=(raw.size+proof.size+1)^3
  let (A,r) ← readArena cap {w:=proof}
  let (cnf,n) ← parseRaw raw
  let tgt ← target A cnf
  let (count,c) ← readNat r
  if count>c.w.size-c.i-1 then none else
  let mut c:=c
  let mut n:=n
  let mut ls : Array Nat := #[]
  let mut total:=0
  let mut exts:=0
  for _ in [:count] do
    let (k,r) ← readNat c
    let (rule,r) ← readNat r
    let (np,r) ← readNat r
    let (prem,r) ← manyNat np r
    c:=r
    let mv ← A.mv[k]?
    if rule=100 then
      if np != 0 then return ← none
      let (z,r) ← readNat c
      let (a,r) ← readLit r
      let (b,r) ← readLit r
      c:=r
      if z != n+1 || max a.1 b.1>n then return ← none
      let zf ← node A 2 z 0
      let af ← lnode A a
      let bf ← lnode A b
      let gate ← node A 5 af bf
      let eq ← node A 7 zf gate
      if k != eq then return ← none
      n:=z
      exts:=exts+1
    else
      let (arity,ps,out) ← rules[rule]?
      if np != ps.length then return ← none
      let (env,r) ← manyNat arity c
      c:=r
      for j in env do
        let v ← A.mv[j]?
        if v>n then return ← none
      for (p,j) in ps.zip prem.toList do
        let old ← ls[j]?
        let expect ← pnode A env p
        if old != expect then return ← none
      let k' ← pnode A env out
      if k != k' then return ← none
    if mv>n then return ← none
    total:=total+(←A.sz[k]?)
    if total>cap then return ← none
    ls:=ls.push k
  let (endLine,tailC) ← readNat c
  if tailC.i+1 != proof.size || ls[endLine]?  !=  some tgt then none
  else some (A.sz.size,ls.size,exts,total)

end EFNative2545

def main (args : List String) : IO UInt32 := do
  match args with
  | [a,b] =>
    let raw ← IO.FS.readBinFile a
    let proof ← IO.FS.readBinFile b
    let result:=EFNative2545.checkEF raw proof
    IO.println s!"Lean marked EF result {repr result}; raw {raw.size}, proof {proof.size}"
    return if result.isSome then 0 else 1
  | _ => return 2
