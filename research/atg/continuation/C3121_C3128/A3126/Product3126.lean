import Std
namespace A3126

def controlRun {P L : Type} (δ : P→L→Option P) : P→List L→Option P
  | p, []=>some p
  | p, a::as=>do controlRun δ (←δ p a) as

def productStep {P X L : Type} (δ : P→L→Option P) (act : P→L→X→Option X)
    (s : P×X) (a : L) : Option (P×X) := do
  let p ← δ s.1 a
  let x ← act s.1 a s.2
  return (p,x)

def run {P X L : Type} (f : P×X→L→Option (P×X)) : P×X→List L→Option (P×X)
  | s, []=>some s
  | s, a::as=>do run f (←f s a) as

def Live {P L : Type} (δ : P→L→Option P) (accept : P→Prop) (p : P) : Prop :=
  ∃ ws q,controlRun δ p ws=some q ∧ accept q

theorem run_projection {P X L : Type} (δ : P→L→Option P)
    (act : P→L→X→Option X) (s t : P×X) (ws : List L)
    (h : run (productStep δ act) s ws=some t) :
    controlRun δ s.1 ws=some t.1 := by
  induction ws generalizing s with
  | nil=>
    cases h
    rfl
  | cons a as ih=>
    simp only [run,productStep] at h
    cases hp:δ s.1 a <;> simp [hp] at h
    rename_i q
    cases hx:act s.1 a s.2 <;> simp [hx] at h
    rename_i y
    have hr:=ih (q,y) h
    simpa [controlRun,hp] using hr

def trimStep {P X L : Type} (δ : P→L→Option P) (act : P→L→X→Option X)
    (live : P→Bool) (s : P×X) (a : L) : Option (P×X) := do
  let t ← productStep δ act s a
  if live t.1 then some t else none

/-- Backward coaccessibility of the finite controller is enough to
    retain every genuinely accepting path, even with partial data maps. -/
theorem accepting_trim_preserves {P X L : Type} (δ : P→L→Option P)
    (act : P→L→X→Option X) (live : P→Bool) (accept : P→Prop)
    (hLive : ∀ p,Live δ accept p→live p=true)
    (s t : P×X) (ws : List L)
    (h : run (productStep δ act) s ws=some t) (ha : accept t.1) :
    run (trimStep δ act live) s ws=some t := by
  induction ws generalizing s with
  | nil=>exact h
  | cons a as ih=>
    simp only [run] at h
    cases he:productStep δ act s a with
    | none=>simp [he] at h
    | some u=>
      simp only [he] at h
      have hl:=hLive u.1 ⟨as,t.1,run_projection δ act u t as h,ha⟩
      simp [run,trimStep,he,hl,ih u h]

def Closed {P X L : Type} (f : P×X→L→Option (P×X))
    (alphabet : List L) (states : List (P×X)) : Prop :=
  ∀ s∈states,∀ a∈alphabet,∀ t,f s a=some t→t∈states

theorem closed_run {P X L : Type} (f : P×X→L→Option (P×X))
    (alphabet : List L) (states : List (P×X)) (hc : Closed f alphabet states)
    (s t : P×X) (ws : List L) (hs : s∈states)
    (hw : ∀ a∈ws,a∈alphabet) (h : run f s ws=some t) : t∈states := by
  induction ws generalizing s with
  | nil =>
    cases h
    exact hs
  | cons a as ih =>
    simp only [run] at h
    cases he:f s a with
    | none=>simp [he] at h
    | some u=>
      simp only [he] at h
      exact ih u (hc s hs a (hw a (by simp)) u he)
        (fun z hz=>hw z (by simp [hz])) h

theorem accepted_product_membership {P X L : Type} (δ : P→L→Option P)
    (act : P→L→X→Option X) (live : P→Bool) (accept : P→Prop)
    (hLive : ∀ p,Live δ accept p→live p=true)
    (alphabet : List L) (states : List (P×X))
    (hc : Closed (trimStep δ act live) alphabet states)
    (s t : P×X) (ws : List L) (hs : s∈states)
    (hw : ∀ a∈ws,a∈alphabet) (h : run (productStep δ act) s ws=some t)
    (ha : accept t.1) : t∈states :=
  closed_run _ _ _ hc _ _ _ hs hw (accepting_trim_preserves δ act live accept hLive s t ws h ha)

def ones : List Bool→Nat
  | []=>0
  | b::bs=>b.toNat+ones bs

def oneHotStep (n : Nat) (p : Nat×Nat) (b : Bool) : Option (Nat×Nat) :=
  if p.1<n then some (p.1+1,min 2 (p.2+b.toNat)) else none

theorem oneHot_run_exact (n i c : Nat) (ws : List Bool)
    (hc : c≤2) (hi : i≤n) :
    controlRun (oneHotStep n) (i,c) ws =
      if i+ws.length≤n then some (i+ws.length,min 2 (c+ones ws)) else none := by
  induction ws generalizing i c with
  | nil => simp [controlRun,ones,hi,Nat.min_eq_right hc]
  | cons b bs ih =>
    by_cases hh : i<n
    · simp only [controlRun,oneHotStep,hh,↓reduceIte]
      change controlRun (oneHotStep n) (i+1,min 2 (c+b.toNat)) bs = _
      rw [ih (i+1) (min 2 (c+b.toNat)) (Nat.min_le_left ..) (by omega)]
      simp only [List.length_cons,ones]
      have he : i+1+bs.length=i+(bs.length+1) := by omega
      rw [he]
      have hm : min 2 (min 2 (c+b.toNat)+ones bs)=min 2 (c+(b.toNat+ones bs)) := by omega
      rw [hm]
    · simp [controlRun,oneHotStep,hh,List.length_cons]
      omega

/-- The finite controller accepts exactly fixed-width one-hot streams. -/
theorem oneHot_accept_iff (n : Nat) (ws : List Bool) :
    controlRun (oneHotStep n) (0,0) ws=some (n,1) ↔ ws.length=n ∧ ones ws=1 := by
  rw [oneHot_run_exact _ _ _ _ (by omega) (by omega)]
  simp only [Nat.zero_add]
  split <;> simp_all <;> omega

#print axioms oneHot_run_exact
#print axioms oneHot_accept_iff

#print axioms run_projection
#print axioms accepting_trim_preserves
#print axioms closed_run
#print axioms accepted_product_membership
end A3126
