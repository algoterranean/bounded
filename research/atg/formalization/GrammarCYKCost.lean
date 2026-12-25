import GrammarCYKAlgorithm

/-! Instrumented executable bottom-up CYK algorithm. Every visited
list cell, predicate and mapping step is explicitly charged. The cost
bound counts scalar comparisons, Boolean operations and list cell
operations (not a claimed Lean runtime benchmark). -/
namespace ATG.GrammarCYKCost
open ATG.GrammarCYKAlgorithm ATG.GrammarRecords

def scanAny {α : Type} (p : α→Bool×Nat) : List α→Bool×Nat
  | [] => (false,1)
  | x::xs =>
    let b := p x
    if b.1 then (true,b.2+2)
    else let r := scanAny p xs; (r.1,r.2+b.2+2)

theorem scanAny_value {α : Type} (p : α→Bool×Nat) (xs : List α) :
    (scanAny p xs).1=xs.any (fun x=>(p x).1) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : (p x).1 <;> simp [scanAny,h,ih]

theorem scanAny_cost {α : Type} (p : α→Bool×Nat) (xs : List α) (B : Nat) (h : ∀ x∈xs,(p x).2≤B) :
    (scanAny p xs).2≤xs.length*(B+2)+1 := by
  induction xs with
  | nil => simp [scanAny]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    rw [scanAny]
    split
    · simp only [List.length_cons,Nat.succ_mul]
      omega
    · simp only [List.length_cons,Nat.succ_mul]
      omega

def scanGet : List Bool→Nat→Bool×Nat
  | [],_ => (false,1)
  | x::_,0 => (x,1)
  | _::xs,k+1 => let r:=scanGet xs k; (r.1,r.2+1)

theorem scanGet_value (F : List Bool) (i : Nat) :
    (scanGet F i).1=F[i]?.getD false := by
  induction F generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [scanGet,ih]

theorem scanGet_cost (F : List Bool) (i : Nat) :
    (scanGet F i).2≤F.length+1 := by
  induction F generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => simp [scanGet]
    | succ i =>
      have h:=ih i
      change (scanGet xs i).2+1≤xs.length+1+1
      omega

def lookupRun (L : List Entry) (a i j : Nat) : Bool×Nat :=
  scanAny (fun x=>(x.1==a && x.2.1==i && x.2.2.1==j && x.2.2.2,8)) L

theorem lookupRun_value (L : List Entry) (a i j : Nat) :
    (lookupRun L a i j).1=lookup L a i j := by rw [lookupRun,scanAny_value]; rfl

theorem lookupRun_cost (L : List Entry) (a i j : Nat) :
    (lookupRun L a i j).2≤10*L.length+1 := by
  have h := scanAny_cost
    (fun x : Entry=>(x.1==a && x.2.1==i && x.2.2.1==j && x.2.2.2,8)) L 8
    (fun _ _=>Nat.le_refl _)
  simpa [lookupRun,Nat.mul_comm] using h

def splitRun (L : List Entry) (i j b c k : Nat) : Bool×Nat :=
  let u := lookupRun L b i k
  let v := lookupRun L c k j
  (decide (i<k ∧ k<j) && u.1 && v.1, u.2+v.2+8)

theorem splitRun_value (L : List Entry) (i j b c k : Nat) :
    (splitRun L i j b c k).1= (decide (i<k ∧ k<j) && lookup L b i k && lookup L c k j) := by
  simp [splitRun,lookupRun_value]

theorem splitRun_cost (L : List Entry) (i j b c k : Nat) :
    (splitRun L i j b c k).2≤20*L.length+10 := by
  have h1:=lookupRun_cost L b i k
  have h2:=lookupRun_cost L c k j
  change (lookupRun L b i k).2+(lookupRun L c k j).2+8≤20*L.length+10
  omega

def ruleRun (F : List Bool) (n a i j : Nat) (L : List Entry) (r : Rule) : Bool×Nat :=
  match r with
  | .terminal b t =>
    let u:=scanGet F i
    (b==a && j==i+1 && u.1==t,u.2+8)
  | .binary x b c =>
    let u:=scanAny (splitRun L i j b c) (List.range (n+1))
    (x==a && u.1,u.2+4)

def ruleBudget (F : List Bool) (n l : Nat) :=
  F.length+9+(n+1)*(20*l+12)+5

theorem ruleRun_cost (F : List Bool) (n a i j : Nat) (L : List Entry) (r : Rule) :
    (ruleRun F n a i j L r).2≤ruleBudget F n L.length := by
  cases r with
  | terminal b t =>
    have h:=scanGet_cost F i
    change (scanGet F i).2+8≤ruleBudget F n L.length
    unfold ruleBudget
    omega
  | binary x b c =>
    have h:=scanAny_cost (splitRun L i j b c) (List.range (n+1)) (20*L.length+10)
      (fun k _=>splitRun_cost _ _ _ _ _ _)
    rw [List.length_range] at h
    change (scanAny (splitRun L i j b c) (List.range (n+1))).2+4≤ruleBudget F n L.length
    change _≤(n+1)*(20*L.length+12)+1 at h
    unfold ruleBudget
    omega

def cellRun (rs : List Rule) (F : List Bool) (n a i j : Nat) (L : List Entry) : Bool×Nat :=
  scanAny (ruleRun F n a i j L) rs

theorem cellRun_value (rs : List Rule) (F : List Bool) (n a i j : Nat) (L : List Entry) :
    (cellRun rs F n a i j L).1=cell rs F n a i j L := by
  rw [cellRun,scanAny_value]
  unfold cell
  congr 1
  funext r
  cases r with
  | terminal b t => simp [ruleRun,scanGet_value]
  | binary x b c => simp [ruleRun,scanAny_value,splitRun_value]

theorem cellRun_cost (rs : List Rule) (F : List Bool) (n a i j : Nat) (L : List Entry) :
    (cellRun rs F n a i j L).2≤rs.length*(ruleBudget F n L.length+2)+1 :=
  scanAny_cost _ _ _ (fun r _=>ruleRun_cost _ _ _ _ _ _ _)

def mapRun {α β : Type} (p : α→β×Nat) : List α→List β×Nat
  | [] => ([],1)
  | x::xs =>
    let r:=p x
    let t:=mapRun p xs
    (r.1::t.1,r.2+t.2+2)

theorem mapRun_value {α β : Type} (p : α→β×Nat) (xs : List α) :
    (mapRun p xs).1=xs.map (fun x=>(p x).1) := by
  induction xs <;> simp_all [mapRun]

theorem mapRun_cost {α β : Type} (p : α→β×Nat) (xs : List α) (B : Nat)
    (h : ∀ x∈xs,(p x).2≤B) :
    (mapRun p xs).2≤xs.length*(B+2)+1 := by
  induction xs with
  | nil => simp [mapRun]
  | cons x xs ih =>
    have hx:=h x (by simp)
    have ht:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))
    simp only [mapRun,List.length_cons,Nat.succ_mul]
    omega

def keys (q n : Nat) : List (Nat×Nat×Nat) :=
  (List.range q).flatMap fun a=>(List.range (n+1)).flatMap fun i=>
    (List.range (n+1)).map fun j=>(a,i,j)

theorem keys_length (q n : Nat) : (keys q n).length=q*(n+1)*(n+1) := by
  simp [keys,List.length_flatMap,List.length_map,List.length_range,Nat.mul_assoc]

def rebuild (rs : List Rule) (F : List Bool) (n : Nat) (L : List Entry)
    (x : Nat×Nat×Nat) : Entry×Nat :=
  let r:=cellRun rs F n x.1 x.2.1 x.2.2 L
  ((x.1,x.2.1,x.2.2,r.1),r.2+4)

def stageRun (q n : Nat) (rs : List Rule) (F : List Bool) : Nat→List Entry×Nat
  | 0 => ([],1)
  | k+1 =>
    let prev:=stageRun q n rs F k
    let cur:=mapRun (rebuild rs F n prev.1) (keys q n)
    (cur.1,prev.2+cur.2+10*(keys q n).length+10*(q+n+1)+1)

theorem stageRun_value (q n : Nat) (rs : List Rule) (F : List Bool) (k : Nat) :
    (stageRun q n rs F k).1=stage q n rs F k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [stageRun,stage,mapRun_value,ih,rebuild,cellRun_value,keys,List.map_flatMap,List.map_map,Function.comp_def]

def stageBudget (q n r f : Nat) :=
  q*(n+1)*(n+1)*(r*(f+9+(n+1)*(20*(q*(n+1)*(n+1))+12)+5+2)+7)
    +10*(q*(n+1)*(n+1))+10*(q+n+1)+2

theorem stageRun_cost (q n : Nat) (rs : List Rule) (F : List Bool) (k : Nat) :
    (stageRun q n rs F k).2≤k*stageBudget q n rs.length F.length+1 := by
  induction k with
  | zero => simp [stageRun]
  | succ k ih =>
    let L := (stageRun q n rs F k).1
    have hL : L.length≤q*(n+1)*(n+1) := by
      dsimp [L]; rw [stageRun_value]; exact stage_length _ _ _ _ _
    have hstep (x : Nat×Nat×Nat) :
        (rebuild rs F n L x).2≤rs.length*(ruleBudget F n (q*(n+1)*(n+1))+2)+5 := by
      have h := cellRun_cost rs F n x.1 x.2.1 x.2.2 L
      have hm : 20*L.length+12≤20*(q*(n+1)*(n+1))+12 := by omega
      have hm' := Nat.mul_le_mul_left (n+1) hm
      have hB : ruleBudget F n L.length+2≤ruleBudget F n (q*(n+1)*(n+1))+2 := by
        unfold ruleBudget; omega
      have hh := Nat.mul_le_mul_left rs.length hB
      change (cellRun rs F n x.1 x.2.1 x.2.2 L).2+4≤_
      omega
    have hc := mapRun_cost (rebuild rs F n L) (keys q n)
      (rs.length*(ruleBudget F n (q*(n+1)*(n+1))+2)+5) (fun x _=>hstep x)
    rw [keys_length] at hc
    change (stageRun q n rs F k).2+(mapRun (rebuild rs F n L) (keys q n)).2+
      10*(keys q n).length+10*(q+n+1)+1 ≤ (k+1)*stageBudget q n rs.length F.length+1
    rw [keys_length,Nat.add_mul,Nat.one_mul]
    have hb : stageBudget q n rs.length F.length =
      q*(n+1)*(n+1)*(rs.length*(ruleBudget F n (q*(n+1)*(n+1))+2)+7)+
        10*(q*(n+1)*(n+1))+10*(q+n+1)+2 := rfl
    rw [hb] at ih ⊢
    have hc' : (mapRun (rebuild rs F n L) (keys q n)).2≤
      q*(n+1)*(n+1)*(rs.length*(ruleBudget F n (q*(n+1)*(n+1))+2)+7)+1 := by
      simpa [Nat.add_assoc] using hc
    omega

#print axioms scanAny_value
#print axioms scanAny_cost
#print axioms scanGet_value
#print axioms scanGet_cost
#print axioms lookupRun_value
#print axioms lookupRun_cost
#print axioms splitRun_value
#print axioms splitRun_cost
#print axioms ruleRun_cost
#print axioms cellRun_value
#print axioms cellRun_cost
#print axioms mapRun_value
#print axioms mapRun_cost
#print axioms keys_length
#print axioms stageRun_value
#print axioms stageRun_cost
end ATG.GrammarCYKCost
