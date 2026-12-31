import BinaryPVFormation

/-! Pointwise *two-level* length profiles for the actual intrinsic formed
binary PV language. Long data may be processed by arbitrarily complex
notation-recursion steps; only the actual certified cap controls output.
No running-time bound on the capped operation in the short parameter. -/
namespace ATG.R3461
open ATG.BinaryPVFormation ATG.BinaryPVCut

abbrev Prof := Bool × Nat
def measure (long : Bool) (x : Nat) : Nat :=
  if long then x.size.size else x.size
def fits (p : Prof) (x : Nat) : Prop := measure p.1 x ≤ p.2

def blend (p q : Prof) : Prof :=
  (p.1 || q.1, p.2 + q.2 + p.2*q.2 + 4)

theorem measure_mono (b : Bool) {x y : Nat} (h : x ≤ y) :
    measure b x ≤ measure b y := by
  cases b <;> simp [measure,Nat.size_le_size h,Nat.size_le_size (Nat.size_le_size h)]

theorem measure_upgrade (b c : Bool) (h : b = true → c = true) (x : Nat) :
    measure c x ≤ measure b x := by
  cases b <;> cases c <;> simp_all [measure,size_self_le]

theorem left_blend (p q : Prof) (x : Nat) (h : fits p x) :
    measure (blend p q).1 x ≤ p.2 := by
  apply le_trans (measure_upgrade p.1 (blend p q).1 ?_ x) h
  intro hp; simp [blend,hp]
theorem right_blend (p q : Prof) (x : Nat) (h : fits q x) :
    measure (blend p q).1 x ≤ q.2 := by
  apply le_trans (measure_upgrade q.1 (blend p q).1 ?_ x) h
  intro hq; simp [blend,hq]

theorem measure_succ (b : Bool) (x : Nat) :
    measure b (x+1) ≤ measure b x+1 := by
  cases b
  · exact size_succ_bound x
  · exact le_trans (Nat.size_le_size (size_succ_bound x)) (size_succ_bound x.size)

theorem measure_add (b : Bool) (x y : Nat) :
    measure b (x+y) ≤ measure b x + measure b y + 2 := by
  cases b
  · change (x+y).size ≤ x.size+y.size+2
    exact le_trans (size_add_bound x y) (by omega)
  · change (x+y).size.size ≤ x.size.size+y.size.size+2
    have h := Nat.size_le_size (size_add_bound x y)
    have h' := size_succ_bound (x.size+y.size)
    have h'' := size_add_bound x.size y.size
    omega

theorem measure_mul (b : Bool) (x y : Nat) :
    measure b (x*y) ≤ measure b x + measure b y + 1 := by
  cases b
  · change (x*y).size ≤ x.size+y.size+1
    exact le_trans (size_mul_bound x y) (by omega)
  · exact le_trans (Nat.size_le_size (size_mul_bound x y)) (size_add_bound x.size y.size)

theorem measure_smash (b : Bool) (x y : Nat) :
    measure b (smash x y) ≤
      measure b x + measure b y + (measure b x)*(measure b y) + 4 := by
  have he : (smash x y).size=x.size*y.size+1 := by simp [smash,Nat.size_pow]
  cases b
  · change (smash x y).size ≤ x.size+y.size+x.size*y.size+4
    omega
  · change (smash x y).size.size ≤ x.size.size+y.size.size+x.size.size*y.size.size+4
    rw [he]
    have hs := size_succ_bound (x.size*y.size)
    have hm := size_mul_bound x.size y.size
    omega

theorem fits_succ (p : Prof) {x : Nat} (hx : fits p x) :
    fits (p.1,p.2+1) (x+1) := by
  exact le_trans (measure_succ p.1 x) (Nat.add_le_add_right hx 1)

theorem fits_len (p : Prof) {x : Nat} (hx : fits p x) :
    fits (false,p.2) x.size := by
  cases p with
  | mk b k =>
    cases b
    · exact le_trans (size_self_le x.size) hx
    · exact hx

theorem fits_msp (p : Prof) {x y : Nat} (hx : fits p x) :
    fits p (msp x y) :=
  le_trans (measure_mono p.1 (Nat.div_le_self x (2^y))) hx

theorem fits_add (p q : Prof) {x y : Nat} (hx : fits p x) (hy : fits q y) :
    fits (blend p q) (x+y) := by
  have h1 := left_blend p q x hx
  have h2 := right_blend p q y hy
  have h := measure_add (blend p q).1 x y
  change measure (blend p q).1 (x+y) ≤ p.2+q.2+p.2*q.2+4
  omega

theorem fits_mul (p q : Prof) {x y : Nat} (hx : fits p x) (hy : fits q y) :
    fits (blend p q) (x*y) := by
  have h1 := left_blend p q x hx
  have h2 := right_blend p q y hy
  have h := measure_mul (blend p q).1 x y
  change measure (blend p q).1 (x*y) ≤ p.2+q.2+p.2*q.2+4
  omega

theorem fits_smash (p q : Prof) {x y : Nat} (hx : fits p x) (hy : fits q y) :
    fits (blend p q) (smash x y) := by
  have h1 := left_blend p q x hx
  have h2 := right_blend p q y hy
  have h := measure_smash (blend p q).1 x y
  have hm := Nat.mul_le_mul h1 h2
  change measure (blend p q).1 (smash x y) ≤ p.2+q.2+p.2*q.2+4
  omega

mutual
def codeProf : {n : Nat} → Code n → (Fin n→Prof) → Prof
  | _, .zero, _ => (false,0)
  | _, .succ,p => ((p 0).1,(p 0).2+1)
  | _, .add,p => blend (p 0) (p 1)
  | _, .mul,p => blend (p 0) (p 1)
  | _, .len,p => (false,(p 0).2)
  | _, .msp,p => p 0
  | _, .smash,p => blend (p 0) (p 1)
  | _, .compose t,p => termProf t p
  | _, .notation _ _ _ b,p => codeProf b p
def termProf : {n : Nat} → Term n → (Fin n→Prof) → Prof
  | _, .var j,p => p j
  | _, .app f ts,p => codeProf f (fun j=>termProf (ts j) p)
end

mutual
theorem codeProf_sound : {n : Nat} → (c : Code n) →
    (p : Fin n→Prof) → (x : Args n) →
    (∀ j, fits (p j) (x j)) → fits (codeProf c p) (evalCode c x)
  | _, .zero, _, _, _ => by simp [codeProf,evalCode,fits,measure]
  | _, .succ, p,x,h => fits_succ (p 0) (h 0)
  | _, .add,p,x,h => fits_add (p 0) (p 1) (h 0) (h 1)
  | _, .mul,p,x,h => fits_mul (p 0) (p 1) (h 0) (h 1)
  | _, .len,p,x,h => fits_len (p 0) (h 0)
  | _, .msp,p,x,h => fits_msp (p 0) (h 0)
  | _, .smash,p,x,h => fits_smash (p 0) (p 1) (h 0) (h 1)
  | _, .compose t,p,x,h => termProf_sound t p x h
  | _, .notation g h0 h1 b,p,x,h =>
    le_trans (measure_mono (codeProf b p).1 (notation_bound g h0 h1 b x))
      (codeProf_sound b p x h)
theorem termProf_sound : {n : Nat} → (t : Term n) →
    (p : Fin n→Prof) → (x : Args n) →
    (∀ j, fits (p j) (x j)) → fits (termProf t p) (evalTerm t x)
  | _, .var j,p,x,h => h j
  | _, .app f ts,p,x,h => codeProf_sound f
    (fun j=>termProf (ts j) p) (fun j=>evalTerm (ts j) x)
    (fun j=>termProf_sound (ts j) p x h)
end

theorem short_term_bound {n : Nat} (t : Term n) (p : Fin n→Prof)
    (x : Args n) (h : ∀ j, fits (p j) (x j))
    (hs : (termProf t p).1 = false) :
    (evalTerm t x).size ≤ (termProf t p).2 := by
  simpa [fits,measure,hs] using termProf_sound t p x h

-- Actual notation code may contain arbitrary recursion steps and base,
-- yet short cap alone proves short result independently of those steps.
theorem arbitrary_body_short_cap {n : Nat} (g : Code n)
    (h0 h1 : Code (n+2)) (b : Code (n+1)) (p : Fin (n+1)→Prof)
    (x : Args (n+1)) (hx : ∀ j, fits (p j) (x j))
    (hs : (codeProf b p).1 = false) :
    (evalCode (.notation g h0 h1 b) x).size ≤ (codeProf b p).2 := by
  have h := codeProf_sound (.notation g h0 h1 b) p x hx
  simpa [codeProf,fits,measure,hs] using h


/-- Literal nonnegative polynomial expressions, whose variables are
the chosen short or double-log input budgets, not the input words. -/
inductive PExpr (n : Nat) : Type where
  | v : Fin n → PExpr n
  | c : Nat → PExpr n
  | plus : PExpr n → PExpr n → PExpr n
  | times : PExpr n → PExpr n → PExpr n

def peval {n : Nat} (x : Fin n→Nat) : PExpr n → Nat
  | .v j => x j
  | .c k => k
  | .plus a b => peval x a + peval x b
  | .times a b => peval x a * peval x b

def blendExpr {n : Nat} (a b : PExpr n) : PExpr n :=
  .plus (.plus (.plus a b) (.times a b)) (.c 4)

mutual
def codePoly : {n m : Nat} → Code n → (Fin n→PExpr m) → PExpr m
  | _,_,.zero,_ => .c 0
  | _,_,.succ,p => .plus (p 0) (.c 1)
  | _,_,.add,p => blendExpr (p 0) (p 1)
  | _,_,.mul,p => blendExpr (p 0) (p 1)
  | _,_,.len,p => p 0
  | _,_,.msp,p => p 0
  | _,_,.smash,p => blendExpr (p 0) (p 1)
  | _,_,.compose t,p => termPoly t p
  | _,_,.notation _ _ _ b,p => codePoly b p
def termPoly : {n m : Nat} → Term n → (Fin n→PExpr m) → PExpr m
  | _,_,.var j,p => p j
  | _,_,.app f ts,p => codePoly f (fun j=>termPoly (ts j) p)
end

mutual
theorem codePoly_exact : {n m : Nat} → (c : Code n) →
    (p : Fin n→Prof) → (e : Fin n→PExpr m) → (v : Fin m→Nat) →
    (∀ j, (p j).2=peval v (e j)) →
    (codeProf c p).2=peval v (codePoly c e)
  | _,_,.zero,_,_,_,_ => rfl
  | _,_,.succ,p,e,v,h => by simp [codeProf,codePoly,peval,h]
  | _,_,.add,p,e,v,h => by simp [codeProf,codePoly,blend,blendExpr,peval,h]
  | _,_,.mul,p,e,v,h => by simp [codeProf,codePoly,blend,blendExpr,peval,h]
  | _,_,.len,p,e,v,h => h 0
  | _,_,.msp,p,e,v,h => h 0
  | _,_,.smash,p,e,v,h => by simp [codeProf,codePoly,blend,blendExpr,peval,h]
  | _,_,.compose t,p,e,v,h => termPoly_exact t p e v h
  | _,_,.notation _ _ _ b,p,e,v,h => codePoly_exact b p e v h
theorem termPoly_exact : {n m : Nat} → (t : Term n) →
    (p : Fin n→Prof) → (e : Fin n→PExpr m) → (v : Fin m→Nat) →
    (∀ j, (p j).2=peval v (e j)) →
    (termProf t p).2=peval v (termPoly t e)
  | _,_,.var j,p,e,v,h => h j
  | _,_,.app f ts,p,e,v,h =>
    codePoly_exact f (fun j=>termProf (ts j) p)
      (fun j=>termPoly (ts j) e) v
      (fun j=>termPoly_exact (ts j) p e v h)
end

mutual
theorem codeTag_exact : {n : Nat} → (c : Code n) →
    (p q : Fin n→Prof) → (∀ j, (p j).1=(q j).1) →
    (codeProf c p).1=(codeProf c q).1
  | _,.zero,_,_,_ => rfl
  | _,.succ,p,q,h => h 0
  | _,.add,p,q,h => by simp [codeProf,blend,h]
  | _,.mul,p,q,h => by simp [codeProf,blend,h]
  | _,.len,_,_,_ => rfl
  | _,.msp,p,q,h => h 0
  | _,.smash,p,q,h => by simp [codeProf,blend,h]
  | _,.compose t,p,q,h => termTag_exact t p q h
  | _,.notation _ _ _ b,p,q,h => codeTag_exact b p q h
theorem termTag_exact : {n : Nat} → (t : Term n) →
    (p q : Fin n→Prof) → (∀ j, (p j).1=(q j).1) →
    (termProf t p).1=(termProf t q).1
  | _,.var j,p,q,h => h j
  | _,.app f ts,p,q,h =>
    codeTag_exact f (fun j=>termProf (ts j) p)
      (fun j=>termProf (ts j) q) (fun j=>termTag_exact (ts j) p q h)
end

-- The static inferred short flag can be checked at *zero budgets*.
-- The certified numerical output bound is an actual finite polynomial
-- expression in the supplied input measures.
theorem static_short_polynomial {n : Nat} (t : Term n)
    (tags : Fin n→Bool) (v : Fin n→Nat) (x : Args n)
    (h : ∀ j, measure (tags j) (x j)≤v j)
    (hs : (termProf t (fun j=>(tags j,0))).1=false) :
    (evalTerm t x).size ≤ peval v (termPoly t PExpr.v) := by
  have ht := termTag_exact t (fun j=>(tags j,v j)) (fun j=>(tags j,0))
    (fun _=>rfl)
  have hp := termPoly_exact t (fun j=>(tags j,v j)) PExpr.v v (fun _=>rfl)
  rw [←hp]
  exact short_term_bound t _ x h (ht.trans hs)

#print axioms measure_upgrade
#print axioms measure_succ
#print axioms measure_add
#print axioms measure_mul
#print axioms measure_smash
#print axioms codeProf_sound
#print axioms termProf_sound
#print axioms short_term_bound
#print axioms arbitrary_body_short_cap
#print axioms codePoly_exact
#print axioms termPoly_exact
#print axioms codeTag_exact
#print axioms termTag_exact
#print axioms static_short_polynomial
end ATG.R3461
