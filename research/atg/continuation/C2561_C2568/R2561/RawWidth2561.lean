import ByteCore2561
namespace EFNative2545

abbrev RawRes := Array (Array Lit) × Nat
abbrev TokState := MProd (Option RawRes) (Array Nat)
abbrev RawCState := MProd (Option RawRes) (MProd (Array Lit) (MProd Bool (MProd Nat Nat)))
abbrev RawFState := MProd (Option RawRes) (MProd (Array (Array Lit)) (MProd Nat Nat))

def tokStep (w : ByteArray) (i : Nat) (s : TokState) : Option (ForInStep TokState) :=
  let a:=w[3*i]!;let b:=w[3*i+1]!;let c:=w[3*i+2]!
  if max a (max b c)>1 then none else
  some (.yield ⟨none,s.snd.push (4*a.toNat+2*b.toNat+c.toNat)⟩)

def nameStep (ts : Array Nat) (s : MProd Nat Nat) : Option (ForInStep (MProd Nat Nat)) :=
  if s.fst<ts.size && ts[s.fst]! == 4 then some (.yield ⟨s.fst+1,s.snd+1⟩)
  else some (.done ⟨s.fst,s.snd⟩)

def rawCStep (ts : Array Nat) (s : RawCState) : Option (ForInStep RawCState) := do
  let ⟨_,cl,closed,i,n⟩:=s
  if i≥ts.size then none else
  let sign:=ts[i]!
  let i:=i+1
  if sign=1 then some (.done ⟨none,cl,true,i,n⟩) else
  if sign != 2 && sign != 3 then none else
  let out ← forIn [:ts.size-i] (⟨i,0⟩ : MProd Nat Nat) (fun _ s=>nameStep ts s)
  let ⟨i,name⟩:=out
  if name=0 || i≥ts.size || ts[i]! != 5 then none else
  some (.yield ⟨none,cl.push (name,sign==2),closed,i+1,max n name⟩)

def rawFStep (ts : Array Nat) (s : RawFState) : Option (ForInStep RawFState) := do
  let ⟨_,cnf,i,n⟩:=s
  if i=ts.size then some (.done ⟨none,cnf,i,n⟩) else
  if ts[i]! != 0 then none else
  let i:=i+1
  let out ← forIn [:ts.size-i] (⟨none,#[],false,i,n⟩ : RawCState) (fun _ s=>rawCStep ts s)
  let ⟨cl,closed,i,n⟩:=out.snd
  match out.fst with
  | none =>
    if !closed then none else
    some (.yield ⟨none,cnf.push (sortedClause cl),i,n⟩)
  | some a => some (.done ⟨some a,cnf,i,n⟩)

def parseRawFactored (w : ByteArray) : Option RawRes := do
  if w.size=0 || w[w.size-1]! != 1 || (w.size-1)%3!=0 then none else
  let out ← forIn [:(w.size-1)/3] (⟨none,#[]⟩ : TokState) (tokStep w)
  match out.fst with
  | none =>
    let ts:=out.snd
    let res ← forIn [:ts.size] (⟨none,#[],0,0⟩ : RawFState) (fun _ s=>rawFStep ts s)
    match res.fst with
    | none=>some (res.snd.fst,res.snd.snd.snd)
    | some a=>some a
  | some a=>some a

theorem parseRaw_factored (w : ByteArray) : parseRaw w=parseRawFactored w := by
  simp [parseRaw,parseRawFactored,rawFStep,rawCStep,nameStep]
  rfl

def clauseBound (cl : Array Lit) (n : Nat) : Prop :=
  ∀ l∈cl.toList,l.1≤n
def formulaBound (cs : Array (Array Lit)) (n : Nat) : Prop :=
  ∀ c∈cs.toList,clauseBound c n
def clauseInv (base : Nat) (s : RawCState) : Prop :=
  s.fst=none ∧ base≤s.snd.snd.snd.snd ∧ clauseBound s.snd.fst s.snd.snd.snd.snd
def rawInv (s : RawFState) : Prop :=
  s.fst=none ∧ formulaBound s.snd.fst s.snd.snd.snd

theorem dedupLoop_mem {α : Type} (r : α→α→Bool) (xs ys : List α) (l : α)
    (h : l∈List.eraseDupsBy.loop r xs ys) : l∈xs ∨ l∈ys := by
  induction xs generalizing ys with
  | nil => simp [List.eraseDupsBy.loop] at h ⊢; exact h
  | cons x xs ih =>
    unfold List.eraseDupsBy.loop at h
    split at h
    · rcases ih ys h with h|h
      · exact Or.inl (by simp [h])
      · exact Or.inr h
    · rcases ih (x::ys) h with h|h
      · exact Or.inl (by simp [h])
      · rcases List.mem_cons.mp h with rfl|h
        · exact Or.inl (by simp)
        · exact Or.inr h

theorem sortedClause_bound {cl n} (h : clauseBound cl n) :
    clauseBound (sortedClause cl) n := by
  intro l hl
  unfold sortedClause at hl
  simp at hl
  unfold List.eraseDups List.eraseDupsBy at hl
  have hd:=dedupLoop_mem (· == ·) _ [] l hl
  exact h l (List.mem_mergeSort.mp (hd.resolve_right (by simp)))

theorem rawCStep_ok {ts base s t} (hi : clauseInv base s)
    (h : rawCStep ts s=some t) :
    clauseInv base (match t with | .yield u | .done u=>u) := by
  obtain ⟨flag,cl,closed,i,n⟩:=s
  obtain ⟨hf,hbase,hcl⟩:=hi
  by_cases hi':i≥ts.size
  · simp [rawCStep,hi'] at h
  · by_cases hclose:ts[i]! = 1
    · simp [rawCStep,hi',hclose] at h
      subst t
      exact ⟨rfl,hbase,hcl⟩
    · by_cases hsign : ts[i]! != 2 && ts[i]! != 3
      · simp [rawCStep,hi',hclose,hsign] at h
      · simp [rawCStep,hi',hclose,hsign] at h
        obtain ⟨⟨i',name⟩,hr,h⟩:=Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        · contradiction
        · simp at h
          subst t
          refine ⟨rfl,Nat.le_trans hbase (Nat.le_max_left ..),?_⟩
          intro l hl
          simp at hl
          rcases hl with hl|rfl
          · exact Nat.le_trans (hcl l (Array.mem_toList_iff.mpr hl)) (Nat.le_max_left ..)
          · exact Nat.le_max_right ..

theorem rawCLoop_ok {ts base k s t}
    (hi : clauseInv base s)
    (h : forIn [:k] s (fun _ s=>rawCStep ts s)=some t) :
    clauseInv base t := by
  rw [Std.Range.forIn_eq_forIn_range'] at h
  exact forInListInv _ _ (clauseInv base)
    (fun _ s t hs ht=>by cases t <;> exact rawCStep_ok hs ht) hi h

theorem rawFStep_ok {ts s t} (hi : rawInv s) (h : rawFStep ts s=some t) :
    rawInv (match t with | .yield u | .done u=>u) := by
  obtain ⟨flag,cs,i,n⟩:=s
  obtain ⟨hf,hcs⟩:=hi
  by_cases hi':i=ts.size
  · simp [rawFStep,hi'] at h;subst t;exact ⟨rfl,hcs⟩
  · by_cases hstart:ts[i]! = 0
    · simp [rawFStep,hi',hstart] at h
      obtain ⟨out,hout,h⟩:=Option.bind_eq_some_iff.mp h
      have hi2 : clauseInv n (⟨none,#[],false,i+1,n⟩ : RawCState) := ⟨rfl,Nat.le_refl _,by simp [clauseBound]⟩
      have hout' : forIn [:ts.size-(i+1)] (⟨none,#[],false,i+1,n⟩ : RawCState) (fun _ s=>rawCStep ts s)=some out := by simpa using hout
      obtain ⟨hf,hmono,hclb⟩:=rawCLoop_ok hi2 hout'
      obtain ⟨flag,cl,closed,i',n'⟩:=out
      change flag=none at hf
      subst flag
      dsimp only at h
      split at h
      · contradiction
      · simp at h;subst t
        refine ⟨rfl,?_⟩
        intro c hc
        simp at hc
        rcases hc with hc|rfl
        · intro l hl
          exact Nat.le_trans (hcs c (Array.mem_toList_iff.mpr hc) l hl) hmono
        · exact sortedClause_bound hclb
    · simp [rawFStep,hi',hstart] at h

theorem rawFLoop_ok {ts k s t} (hi : rawInv s)
    (h : forIn [:k] s (fun _ s=>rawFStep ts s)=some t) :
    rawInv t := by
  rw [Std.Range.forIn_eq_forIn_range'] at h
  exact forInListInv _ _ rawInv
    (fun _ s t hs ht=>by cases t <;> exact rawFStep_ok hs ht) hi h

theorem tokLoop_flag {w k s t} (hi : s.fst=none)
    (h : forIn [:k] s (tokStep w)=some t) : t.fst=none := by
  rw [Std.Range.forIn_eq_forIn_range'] at h
  apply forInListInv _ _ (fun s : TokState=>s.fst=none) _ hi h
  intro i st t hst ht
  by_cases hb : max w[3*i]! (max w[3*i+1]! w[3*i+2]!) > 1
  · simp [tokStep,hb] at ht
  · simp [tokStep,hb] at ht;subst t;rfl

theorem parseRaw_bound {raw cs n} (h : parseRaw raw=some (cs,n)) : formulaBound cs n := by
  rw [parseRaw_factored] at h
  unfold parseRawFactored at h
  split at h
  · contradiction
  · obtain ⟨out,hout,h⟩:=Option.bind_eq_some_iff.mp h
    have hf:=tokLoop_flag rfl hout
    rw [hf] at h
    dsimp only at h
    obtain ⟨res,hres,h⟩:=Option.bind_eq_some_iff.mp h
    have hi : rawInv (⟨none,#[],0,0⟩ : RawFState) := ⟨rfl,by simp [formulaBound]⟩
    obtain ⟨hf,hb⟩:=rawFLoop_ok hi hres
    rw [hf] at h
    simp at h
    rw [←h.1,←h.2]
    exact hb

#print axioms parseRaw_factored
#print axioms rawCStep_ok
#print axioms rawFStep_ok
#print axioms parseRaw_bound

theorem clause_max_bound {c : List Lit} {n : Nat} (h : ∀ l∈c,l.1≤n) :
    maxVar (clause c)≤n := by
  induction c with
  | nil => simp [clause,maxVar]
  | cons l c ih =>
    have h1:=h l (by simp)
    have h2:=ih (fun l hl=>h l (by simp [hl]))
    simp only [clause,List.foldr_cons,maxVar,lit_bound]
    change max l.1 (maxVar (clause c))≤n
    omega

theorem cnf_max_bound {cs : List (List Lit)} {n : Nat}
    (h : ∀ c∈cs,∀ l∈c,l.1≤n) : maxVar (cnf cs)≤n := by
  induction cs with
  | nil => simp [cnf,maxVar]
  | cons c cs ih =>
    have h1:=clause_max_bound (h c (by simp))
    have h2:=ih (fun c hc=>h c (by simp [hc]))
    simp only [cnf,List.foldr_cons,maxVar]
    change max (maxVar (clause c)) (maxVar (cnf cs))≤n
    omega

theorem actual_raw_width {raw cs n} (h : parseRaw raw=some (cs,n)) :
    maxVar (cnf (cs.toList.map Array.toList))≤n := by
  apply cnf_max_bound
  intro c hc
  obtain ⟨arr,hm,rfl⟩:=List.mem_map.mp hc
  exact parseRaw_bound h arr hm

#print axioms actual_raw_width
end EFNative2545
