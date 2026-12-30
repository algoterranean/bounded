import Std
namespace NativeERSound2537

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev Valuation := Nat → Bool
def flip (p : Lit) : Lit := (p.1, !p.2)
def Holds (v : Valuation) (c : Clause) : Prop :=
  ∃ p ∈ c, v p.1 = p.2
def Satisfies (v : Valuation) (db : List Clause) : Prop :=
  ∀ c ∈ db, Holds v c
def bounded (n : Nat) (c : Clause) : Bool :=
  c.all (fun p => p.1 > 0 && p.1 ≤ n)
def DBBound (n : Nat) (db : List Clause) : Prop :=
  ∀ c ∈ db, bounded n c = true
def subset (a b : Clause) : Bool := a.all (fun p => b.contains p)
def same (a b : Clause) : Bool := subset a b && subset b a
def resolve (a b : Clause) (p : Lit) : Clause :=
  a.filter (· != p) ++ b.filter (· != flip p)

inductive Record where
  | extension (z : Nat) (a b : Lit)
  | tautology (c : Clause)
  | resolution (i j : Nat) (p : Lit) (c : Clause)
  | weakening (i : Nat) (c : Clause)
deriving Repr

abbrev State := Nat × List Clause

def step (s : State) (r : Record) : Option State := do
  let (n, db) := s
  match r with
  | .extension z a b =>
    if z == n+1 && bounded n [a,b] then
      some (z,db ++ [[(z,false),a],[(z,false),b],[(z,true),flip a,flip b]])
    else none
  | .tautology c =>
    if bounded n c && c.any (fun p => c.contains (flip p)) then some (n,db++[c]) else none
  | .resolution i j p c =>
    let a ← db[i]?
    let b ← db[j]?
    if a.contains p && b.contains (flip p) && same (resolve a b p) c && bounded n c then
      some (n,db++[c])
    else none
  | .weakening i c =>
    let a ← db[i]?
    if subset a c && bounded n c then some (n,db++[c]) else none

def run (s : State) : List Record → Option State
  | [] => some s
  | r::rs => (step s r).bind (fun s' => run s' rs)

theorem bounded_mem {n c p} (hc : bounded n c = true) (hp : p ∈ c) : 0 < p.1 ∧ p.1 ≤ n := by
  have h := List.all_eq_true.mp hc p hp
  simpa using h

theorem bounded_mono {n m c} (h : n ≤ m) (hc : bounded n c = true) : bounded m c = true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨h1,h2⟩:=bounded_mem hc hp
  simp [h1,Nat.le_trans h2 h]

theorem subset_mem {a b p} (h : subset a b = true) (hp : p ∈ a) : p ∈ b := by
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h p hp)

theorem weak_sound {v a b} (h : subset a b = true) (ha : Holds v a) : Holds v b := by
  obtain ⟨p,hp,hv⟩:=ha
  exact ⟨p,subset_mem h hp,hv⟩

theorem taut_sound {v c} (h : c.any (fun p => c.contains (flip p)) = true) : Holds v c := by
  obtain ⟨p,hp,hq⟩:=List.any_eq_true.mp h
  have hq := List.contains_iff_mem.mp hq
  by_cases hv:v p.1=p.2
  · exact ⟨p,hp,hv⟩
  · refine ⟨flip p,hq,?_⟩
    cases p with | mk i b =>
      cases b <;> cases he:v i <;> simp_all [flip]

theorem res_sound {v a b p} (ha : Holds v a) (hb : Holds v b) : Holds v (resolve a b p) := by
  obtain ⟨x,hx,hvx⟩:=ha
  obtain ⟨y,hy,hvy⟩:=hb
  by_cases xx:x=p
  · subst x
    have yy:y≠flip p := by
      intro hh
      subst y
      cases p with | mk i t =>
        cases t <;> simp_all [flip]
    exact ⟨y,by simp [resolve,hy,yy],hvy⟩
  · exact ⟨x,by simp [resolve,hx,xx],hvx⟩

def extend (v : Valuation) (z : Nat) (a b : Lit) : Valuation :=
  fun j => if j=z then (v a.1 == a.2) && (v b.1 == b.2) else v j

theorem extend_old {n z db v a b} (hz : n < z) (hB : DBBound n db)
    (hs : Satisfies v db) : Satisfies (extend v z a b) db := by
  intro c hc
  obtain ⟨p,hp,hv⟩:=hs c hc
  have hle := (bounded_mem (hB c hc) hp).2
  have hne : p.1 ≠ z := by omega
  exact ⟨p,hp,by simpa [extend,hne] using hv⟩

theorem extend_new {v a b z} (ha : a.1 < z) (hb : b.1 < z) :
    Satisfies (extend v z a b) [[(z,false),a],[(z,false),b],[(z,true),flip a,flip b]] := by
  have hna : a.1 ≠ z := by omega
  have hnb : b.1 ≠ z := by omega
  have H1 : ∀ p : Lit, p.1 ≠ z → extend v z a b p.1 = v p.1 := by
    intro p hp
    simp [extend,hp]
  intro c hc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl
  · by_cases h:v a.1=a.2
    · exact ⟨a,by simp,(H1 a hna).trans h⟩
    · exact ⟨(z,false),by simp,by simp [extend,h]⟩
  · by_cases h:v b.1=b.2
    · exact ⟨b,by simp,(H1 b hnb).trans h⟩
    · exact ⟨(z,false),by simp,by simp [extend,h]⟩
  · by_cases h:v a.1=a.2
    · by_cases k:v b.1=b.2
      · exact ⟨(z,true),by simp,by simp [extend,h,k]⟩
      · refine ⟨flip b,by simp,?_⟩
        rw [H1 (flip b) hnb]
        cases b with | mk i t => cases t <;> cases he:v i <;> simp_all [flip]
    · refine ⟨flip a,by simp,?_⟩
      rw [H1 (flip a) hna]
      cases a with | mk i t => cases t <;> cases he:v i <;> simp_all [flip]

theorem step_sound {s s' r} (h : step s r = some s')
    (hb : DBBound s.1 s.2) (hs : ∃ v, Satisfies v s.2) :
    DBBound s'.1 s'.2 ∧ ∃ v, Satisfies v s'.2 := by
  obtain ⟨v,hv⟩:=hs
  obtain ⟨n,db⟩:=s
  cases r with
  | extension z a b =>
    simp [step] at h
    obtain ⟨⟨h1,h2⟩,h3⟩:=h
    subst z
    subst s'
    constructor
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact bounded_mono (by omega) (hb c hc)
      · simp at hc
        have ha := bounded_mem h2 (by simp : a∈[a,b])
        have hb' := bounded_mem h2 (by simp : b∈[a,b])
        rcases hc with rfl|rfl|rfl <;> simp [bounded,flip] <;> omega
    · refine ⟨extend v (n+1) a b,?_⟩
      intro c hc
      rcases List.mem_append.mp hc with hc|hc
      · exact extend_old (by omega) hb hv c hc
      · have ha := bounded_mem h2 (by simp : a∈[a,b])
        have hb' := bounded_mem h2 (by simp : b∈[a,b])
        exact extend_new (by omega) (by omega) c hc
  | tautology c =>
    simp only [step] at h
    split at h
    · rename_i hc
      have hc' : bounded n c = true ∧ c.any (fun p => c.contains (flip p)) = true := by simpa only [Bool.and_eq_true] using hc
      obtain ⟨h1,h2⟩:=hc'
      simp at h
      subst s'
      constructor
      · intro d hd
        rcases List.mem_append.mp hd with hd|hd
        · exact hb d hd
        · simp at hd; simpa [hd] using h1
      · refine ⟨v,?_⟩
        intro d hd
        rcases List.mem_append.mp hd with hd|hd
        · exact hv d hd
        · simp at hd; simpa [hd] using (taut_sound (v:=v) h2)
    · simp at h
  | resolution i j p c =>
    simp only [step] at h
    cases hi:db[i]? with
    | none => simp [hi] at h
    | some a =>
      cases hj:db[j]? with
      | none => simp [hi,hj] at h
      | some b =>
        simp [hi,hj] at h
        obtain ⟨⟨⟨_,he⟩,hc⟩,h3⟩:=h
        subst s'
        constructor
        · intro d hd
          rcases List.mem_append.mp hd with hd|hd
          · exact hb d hd
          · simp at hd; simpa [hd] using hc
        · refine ⟨v,?_⟩
          intro d hd
          rcases List.mem_append.mp hd with hd|hd
          · exact hv d hd
          · simp at hd
            subst d
            have ha := hv a (List.mem_of_getElem? hi)
            have hb' := hv b (List.mem_of_getElem? hj)
            have hsub : subset (resolve a b p) c = true := (by simpa only [same,Bool.and_eq_true] using he : subset (resolve a b p) c = true ∧ subset c (resolve a b p) = true).1
            exact weak_sound hsub (res_sound ha hb')
  | weakening i c =>
    simp only [step] at h
    cases hi:db[i]? with
    | none => simp [hi] at h
    | some a =>
      simp [hi] at h
      obtain ⟨⟨he,hc⟩,h3⟩:=h
      subst s'
      constructor
      · intro d hd
        rcases List.mem_append.mp hd with hd|hd
        · exact hb d hd
        · simp at hd; simpa [hd] using hc
      · refine ⟨v,?_⟩
        intro d hd
        rcases List.mem_append.mp hd with hd|hd
        · exact hv d hd
        · simp at hd
          subst d
          exact weak_sound he (hv a (List.mem_of_getElem? hi))

theorem run_sound {s s' rs} (h : run s rs = some s')
    (hb : DBBound s.1 s.2) (hv : ∃ v, Satisfies v s.2) :
    DBBound s'.1 s'.2 ∧ ∃ v,Satisfies v s'.2 := by
  induction rs generalizing s with
  | nil => simp [run] at h; subst s'; exact ⟨hb,hv⟩
  | cons r rs ih =>
    simp only [run] at h
    cases he:step s r with
    | none => simp [he] at h
    | some t =>
      simp [he] at h
      obtain ⟨ht,hvt⟩:=step_sound he hb hv
      exact ih h ht hvt

theorem refutation_sound {s s' rs} {i : Nat}
    (h : run s rs = some s') (hb : DBBound s.1 s.2) (hE:s'.2[i]?=some []) :
    ¬ ∃ v,Satisfies v s.2 := by
  intro hv
  obtain ⟨_,v,hv'⟩ := run_sound h hb hv
  obtain ⟨p,hp,_⟩ := hv' [] (List.mem_of_getElem? hE)
  simp at hp

#print axioms res_sound
#print axioms extend_new
#print axioms step_sound
#print axioms run_sound
#print axioms refutation_sound

abbrev Word := List Bool
def unmark (w : Word) : Option Word :=
  if w.getLast? = some true then some w.dropLast else none

def unaryRead : Word → Nat → Option (Nat × Word)
  | [],_ => none
  | false::rest,k => some (k,rest)
  | true::rest,k => unaryRead rest (k+1)

def bitsRead : Nat → Word → Option (Nat × Bool × Word)
  | 0,w => some (0,false,w)
  | _+1,[] => none
  | k+1,b::bs => do
    let (v,last,rest) ← bitsRead k bs
    some ((if b then 1 else 0)+2*v,if k=0 then b else last,rest)

def readNat (w : Word) : Option (Nat × Word) := do
  let (k,r) ← unaryRead w 0
  let (v,last,t) ← bitsRead k r
  if k=0 || last then some (v,t) else none

def readLit (w : Word) : Option (Lit × Word) := do
  let (v,r) ← readNat w
  if v=0 then none else
  match r with
  | [] => none
  | b::t => some ((v,b),t)

def manyRead (f : Word → Option (α × Word)) :
    Nat → Word → Option (List α × Word)
  | 0,w => some ([],w)
  | n+1,w => do
    let (x,r) ← f w
    let (xs,t) ← manyRead f n r
    some (x::xs,t)

def countedRead (f : Word → Option (α × Word)) (w : Word) : Option (List α × Word) := do
  let (n,r) ← readNat w
  if n≤r.length then manyRead f n r else none

def readClause (w : Word) : Option (Clause × Word) := do
  let (c,r) ← countedRead readLit w
  if c.eraseDups.length == c.length then some (c,r) else none

def readRecord (w : Word) : Option (Record × Word) := do
  let (tag,r) ← readNat w
  match tag with
  | 0 => do
    let (z,r) ← readNat r
    let (a,r) ← readLit r
    let (b,r) ← readLit r
    some (.extension z a b,r)
  | 1 => do
    let (c,r) ← readClause r
    some (.tautology c,r)
  | 2 => do
    let (i,r) ← readNat r
    let (j,r) ← readNat r
    let (p,r) ← readLit r
    let (c,r) ← readClause r
    some (.resolution i j p c,r)
  | 3 => do
    let (i,r) ← readNat r
    let (c,r) ← readClause r
    some (.weakening i c,r)
  | _ => none

def readProof (w : Word) : Option (List Record × Nat) := do
  let r ← unmark w
  let (p,r) ← countedRead readRecord r
  let (i,r) ← readNat r
  if r.isEmpty then some (p,i) else none

def tokens : Word → Option (List Nat)
  | [] => some []
  | a::b::c::w => do
    let tail ← tokens w
    some (((if a then 4 else 0)+(if b then 2 else 0)+(if c then 1 else 0))::tail)
  | _ => none

def readName : List Nat → Nat → Option (Nat × List Nat)
  | 4::ts,k => readName ts (k+1)
  | 5::ts,k => if k>0 then some (k,ts) else none
  | _,_ => none

def rawClause : Nat → List Nat → Option (Clause × List Nat)
  | 0,_ => none
  | _+1,1::ts => some ([],ts)
  | k+1,sign::ts => do
    if sign=2 || sign=3 then
      let (name,ts) ← readName ts 0
      let (c,ts) ← rawClause k ts
      some ((name, sign=2)::c,ts)
    else none
  | _,_ => none

def rawFormula : Nat → List Nat → Option (List Clause)
  | _,[] => some []
  | 0,_ => none
  | k+1,0::ts => do
    let (c,ts) ← rawClause (k+1) ts
    let r ← rawFormula k ts
    some (c::r)
  | _,_ => none

def parseRaw (w : Word) : Option (List Clause) := do
  let w ← unmark w
  let ts ← tokens w
  rawFormula ts.length ts

def maxVar (db : List Clause) : Nat :=
  db.foldl (fun m c => c.foldl (fun k p => max k p.1) m) 0

def checkRaw (raw proof : Word) : Bool :=
  match parseRaw raw, readProof proof with
  | some db,some (rs,i) =>
    let n:=maxVar db
    if db.all (bounded n) then
      match run (n,db) rs with
      | some s => s.2[i]? == some []
      | none => false
    else false
  | _,_ => false

theorem checkRaw_sound {raw proof db}
    (hp : parseRaw raw = some db) (hc : checkRaw raw proof = true) :
    ¬ ∃ v,Satisfies v db := by
  unfold checkRaw at hc
  simp only [hp] at hc
  cases he:readProof proof with
  | none => simp [he] at hc
  | some p =>
    obtain ⟨rs,i⟩:=p
    simp only [he] at hc
    split at hc
    · rename_i hB
      cases hr: run (maxVar db,db) rs with
      | none => simp [hr] at hc
      | some st =>
        simp [hr] at hc
        have hbd : DBBound (maxVar db) db := by
          intro c hmem
          exact List.all_eq_true.mp hB c hmem
        exact refutation_sound hr hbd hc
    · simp at hc

def rawVal (raw marked : Word) : Bool :=
  match parseRaw raw, unmark marked with
  | some db,some a =>
    a.length == maxVar db &&
      db.all (fun c => c.any (fun p => a[p.1-1]? == some p.2))
  | _,_ => false

theorem rawVal_witness {raw marked db}
    (hp : parseRaw raw = some db) (h : rawVal raw marked = true) :
    ∃ v,Satisfies v db := by
  unfold rawVal at h
  simp only [hp] at h
  cases he : unmark marked with
  | none => simp [he] at h
  | some a =>
    simp only [he, Bool.and_eq_true] at h
    refine ⟨fun j=>a[j-1]?.getD false,?_⟩
    intro c hc
    obtain ⟨p,hp,hv⟩ := List.any_eq_true.mp (List.all_eq_true.mp h.2 c hc)
    refine ⟨p,hp,?_⟩
    have hval : a[p.1-1]? = some p.2 := by simpa using hv
    simp [hval]

theorem native_open_sound (raw proof marked : Word)
    (hc : checkRaw raw proof = true) : rawVal raw marked = false := by
  cases hp:parseRaw raw with
  | none => simp [rawVal,hp]
  | some db =>
    cases hv:rawVal raw marked
    · rfl
    · exact False.elim (checkRaw_sound hp hc (rawVal_witness hp hv))

#print axioms native_open_sound

-- actual empty-clause historical row 000 001 + marker; proof count 0,
-- terminal input clause index 0, marker.
example : checkRaw [false,false,false,false,false,true,true]
  [false,false,true] = true := by native_decide
#print axioms checkRaw_sound
end NativeERSound2537

def loadBits (path : System.FilePath) : IO NativeERSound2537.Word := do
  let b ← IO.FS.readBinFile path
  if b.data.any (· > 1) then throw (IO.userError "invalid bit byte")
  return b.data.toList.map (· == 1)

def main (args : List String) : IO UInt32 := do
  match args with
  | [a,b] =>
    let raw ← loadBits a
    let proof ← loadBits b
    let ok:=NativeERSound2537.checkRaw raw proof
    IO.println s!"Lean literal marked raw ER check {ok}; raw {raw.length}, proof {proof.length}"
    return if ok then 0 else 1
  | _ => return 2
