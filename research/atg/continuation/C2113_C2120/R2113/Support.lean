namespace R2113
open ATG.BinaryPVFormation

-- A deliberately conservative constant-zero recognizer. In particular an
-- actual notation recursion capped at zero is zero on every input.
mutual
def zeroCode : {n : Nat} → Code n → Bool
  | _, .zero => true
  | _, .compose t => zeroTerm t
  | _, .notation _ _ _ b => zeroCode b
  | _, _ => false
def zeroTerm : {n : Nat} → Term n → Bool
  | _, .var _ => false
  | _, .app f ts => zeroCode f ||
    match f with
    | .add => zeroTerm (ts 0) && zeroTerm (ts 1)
    | .mul => zeroTerm (ts 0) || zeroTerm (ts 1)
    | .len => zeroTerm (ts 0)
    | .msp => zeroTerm (ts 0)
    | _ => false
end

theorem capZero (a : Nat) : capValue a 0 = 0 := by
  unfold capValue
  split <;> omega

theorem recZero {n : Nat} (g : Args n → Nat) (h0 h1 : Args (n+2) → Nat)
    (b : Args (n+1) → Nat) (hb : ∀ x,b x=0) (x : Args n) (y : Nat) :
    recValue g h0 h1 b x y=0 := by
  rw [recValue]
  split <;> rw [hb] <;> exact capZero _

mutual
theorem zeroCode_sound : {n : Nat} → (c : Code n) → zeroCode c=true →
    ∀ x,evalCode c x=0
  | _, .zero, _ => fun _ => rfl
  | _, .succ, h => by cases h
  | _, .add, h => by cases h
  | _, .mul, h => by cases h
  | _, .len, h => by cases h
  | _, .msp, h => by cases h
  | _, .smash, h => by cases h
  | _, .compose t, h => fun x => zeroTerm_sound t h x
  | _, .notation g h0 h1 b, h => fun x =>
      recZero (evalCode g) (evalCode h0) (evalCode h1) (evalCode b)
        (zeroCode_sound b h) (tail x) (x 0)
theorem zeroTerm_sound : {n : Nat} → (t : Term n) → zeroTerm t=true →
    ∀ x,evalTerm t x=0
  | _, .var _, h => by cases h
  | _, .app .zero _, _ => fun _=>rfl
  | _, .app .succ _, h => by cases h
  | _, .app .add ts, h => by
      intro x
      have hz : zeroTerm (ts 0)=true ∧ zeroTerm (ts 1)=true := Bool.and_eq_true_iff.mp h
      change evalTerm (ts 0) x + evalTerm (ts 1) x = 0
      rw [zeroTerm_sound (ts 0) hz.1 x,zeroTerm_sound (ts 1) hz.2 x]
  | _, .app .mul ts, h => by
      intro x
      have hz : zeroTerm (ts 0)=true ∨ zeroTerm (ts 1)=true := Bool.or_eq_true_iff.mp h
      change evalTerm (ts 0) x * evalTerm (ts 1) x = 0
      rcases hz with h0|h1
      · rw [zeroTerm_sound (ts 0) h0 x]; simp
      · rw [zeroTerm_sound (ts 1) h1 x]; simp
  | _, .app .len ts, h => by
      intro x
      change (evalTerm (ts 0) x).size = 0
      rw [zeroTerm_sound (ts 0) h x]; rfl
  | _, .app .msp ts, h => by
      intro x
      change ATG.BinaryPVCut.msp (evalTerm (ts 0) x) (evalTerm (ts 1) x) = 0
      rw [zeroTerm_sound (ts 0) h x]
      exact Nat.zero_shiftRight _
  | _, .app .smash _, h => by cases h
  | _, .app (.compose t) ts, h => fun x=>zeroTerm_sound t (by simpa [zeroTerm,zeroCode] using h) (fun j=>evalTerm (ts j) x)
  | _, .app (.notation g h0 h1 b) ts, h => fun x=>
      zeroCode_sound (.notation g h0 h1 b) (by simpa [zeroTerm,zeroCode] using h) (fun j=>evalTerm (ts j) x)

end

mutual
def codeDep : {n : Nat} → Code n → Fin n → Bool
  | _, c, i =>
    if zeroCode c then false else
    match c with
    | .zero => false
    | .succ => true
    | .add => true
    | .mul => true
    | .len => true
    | .msp => true
    | .smash => true
    | .compose t => termDep t i
    | .notation g h0 h1 b =>
        Fin.cases true (fun j=>codeDep g j || codeDep h0 j.succ.succ ||
                               codeDep h1 j.succ.succ || codeDep b j.succ) i
def termDep : {n : Nat} → Term n → Fin n → Bool
  | _, t, i =>
    if zeroTerm t then false else
    match t with
    | .var j => decide (i=j)
    | .app f ts => (List.ofFn (fun j=>codeDep f j && termDep (ts j) i)).any id
end

theorem recCongr {n : Nat} (g : Args n → Nat) (h0 h1 : Args (n+2) → Nat)
    (b : Args (n+1) → Nat) (x x' : Args n) (y : Nat)
    (hg : g x=g x')
    (h0eq : ∀ z t,h0 (push z (push t x))=h0 (push z (push t x')))
    (h1eq : ∀ z t,h1 (push z (push t x))=h1 (push z (push t x')))
    (hbeq : ∀ t,b (push t x)=b (push t x')) :
    recValue g h0 h1 b x y=recValue g h0 h1 b x' y := by
  rw [recValue,recValue]
  split
  · rw [hg,hbeq]
  · rename_i hy
    have ih := recCongr g h0 h1 b x x' (y/2) hg h0eq h1eq hbeq
    simp only [ih,hbeq]
    split
    · rw [h0eq]
    · rw [h1eq]
termination_by y
decreasing_by omega

def Agree {n : Nat} (d : Fin n → Bool) (x x' : Args n) : Prop :=
  ∀ i, d i=true → x i=x' i

-- A structural support theorem on the actual archived evaluator.
mutual
theorem codeDep_sound : {n : Nat} → (c : Code n) → ∀ x x',
    Agree (codeDep c) x x' → evalCode c x=evalCode c x'
  | _, .zero, _, _, _ => rfl
  | _, .succ, x, x', h => by
      change x 0+1=x' 0+1
      rw [h 0 rfl]
  | _, .add, x, x', h => by
      change x 0+x 1=x' 0+x' 1
      rw [h 0 rfl,h 1 rfl]
  | _, .mul, x, x', h => by
      change x 0*x 1=x' 0*x' 1
      rw [h 0 rfl,h 1 rfl]
  | _, .len, x, x', h => by
      change (x 0).size=(x' 0).size
      rw [h 0 rfl]
  | _, .msp, x, x', h => by
      change ATG.BinaryPVCut.msp (x 0) (x 1)=ATG.BinaryPVCut.msp (x' 0) (x' 1)
      rw [h 0 rfl,h 1 rfl]
  | _, .smash, x, x', h => by
      change ATG.BinaryPVCut.smash (x 0) (x 1)=ATG.BinaryPVCut.smash (x' 0) (x' 1)
      rw [h 0 rfl,h 1 rfl]
  | _, .compose t, x, x', h => by
      by_cases hz : zeroTerm t=true
      · exact (zeroTerm_sound t hz x).trans (zeroTerm_sound t hz x').symm
      · have hn : zeroTerm t=false := Bool.eq_false_iff.mpr hz
        exact termDep_sound t x x' (fun j hj=>h j (by simpa [codeDep,zeroCode,hn] using hj))
  | _, .notation g h0 h1 b, x, x', h => by
      by_cases hz : zeroCode b=true
      · exact (zeroCode_sound (.notation g h0 h1 b) hz x).trans (zeroCode_sound (.notation g h0 h1 b) hz x').symm
      · have hn : zeroCode b=false := Bool.eq_false_iff.mpr hz
        have hy : x 0=x' 0 := h 0 (by simp [codeDep,zeroCode,hn])
        change recValue (evalCode g) (evalCode h0) (evalCode h1) (evalCode b) (tail x) (x 0)=
          recValue (evalCode g) (evalCode h0) (evalCode h1) (evalCode b) (tail x') (x' 0)
        rw [hy]
        apply recCongr
        · exact codeDep_sound g (tail x) (tail x') (fun j hj=>
            h j.succ (by simp [codeDep,zeroCode,hn,hj]))
        · intro z t
          apply codeDep_sound h0
          intro j hj
          cases j using Fin.cases with
          | zero => rfl
          | succ j =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j => exact h j.succ (by simp [codeDep,zeroCode,hn,hj])
        · intro z t
          apply codeDep_sound h1
          intro j hj
          cases j using Fin.cases with
          | zero => rfl
          | succ j =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j => exact h j.succ (by simp [codeDep,zeroCode,hn,hj])
        · intro t
          apply codeDep_sound b
          intro j hj
          cases j using Fin.cases with
          | zero => rfl
          | succ j => exact h j.succ (by simp [codeDep,zeroCode,hn,hj])
theorem termDep_sound : {n : Nat} → (t : Term n) → ∀ x x',
    Agree (termDep t) x x' → evalTerm t x=evalTerm t x'
  | _, .var j, x, x', h => h j (by simp [termDep,zeroTerm])
  | _, .app f ts, x, x', h => by
      by_cases hz : zeroTerm (.app f ts)=true
      · rw [zeroTerm_sound _ hz x,zeroTerm_sound _ hz x']
      · have hn : zeroTerm (.app f ts)=false := Bool.eq_false_iff.mpr hz
        apply codeDep_sound f
        intro j hj
        apply termDep_sound (ts j)
        intro i hi
        apply h i
        simp only [termDep,hn]
        apply List.any_eq_true.mpr
        refine ⟨true,?_,rfl⟩
        rw [List.mem_ofFn]
        exact ⟨j,by simp [hj,hi]⟩
end

def redact {n : Nat} (d : Fin n → Bool) (x : Args n) : Args n :=
  fun j=>if d j then x j else 0

theorem actualTermRedact {n : Nat} (t : Term n) (x : Args n) :
    evalTerm t x=evalTerm t (redact (termDep t) x) :=
  termDep_sound t x _ (fun j hj=>by simp [redact,hj])

#print axioms zeroCode_sound
#print axioms zeroTerm_sound
#print axioms recCongr
#print axioms codeDep_sound
#print axioms termDep_sound
#print axioms actualTermRedact
end R2113

namespace R2113
open ATG.BinaryPVFormation

def substTerm {n m : Nat} : Term n → (Fin n → Term m) → Term m
  | .var j, a => a j
  | .app f ts, a => .app f (fun j=>substTerm (ts j) a)

theorem evalSubst {n m : Nat} : (t : Term n) → (a : Fin n→Term m) → (x : Args m) →
    evalTerm (substTerm t a) x=evalTerm t (fun j=>evalTerm (a j) x)
  | .var _, _, _ => rfl
  | .app f ts, a, x => by
    change evalCode f (fun j=>evalTerm (substTerm (ts j) a) x)=
      evalCode f (fun j=>evalTerm (ts j) (fun k=>evalTerm (a k) x))
    congr 1
    funext j
    exact evalSubst (ts j) a x

def zeroT (n : Nat) : Term n := .app .zero Fin.elim0

-- Inline compositions for finite fuel; actual caller-specific cap-zero
-- notation sites are eliminated using the archived unconditional bound.
def expandFuel {n : Nat} : Nat → Term n → Term n
  | 0,t => t
  | k+1,.var j => .var j
  | k+1,.app (.compose b) ts => expandFuel k (substTerm b (fun j=>expandFuel k (ts j)))
  | k+1,.app (.notation g h0 h1 b) ts =>
      let a:=fun j=>expandFuel k (ts j)
      if zeroTerm (expandFuel k (.app b a)) then zeroT n else .app (.notation g h0 h1 b) a
  | k+1,.app f ts => .app f (fun j=>expandFuel k (ts j))

theorem evalExpand {n : Nat} (k : Nat) (t : Term n) (x : Args n) :
    evalTerm (expandFuel k t) x=evalTerm t x := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    cases t with
    | var j => rfl
    | app f ts =>
      have ha : (fun j=>evalTerm (expandFuel k (ts j)) x)=(fun j=>evalTerm (ts j) x) := by
        funext j; exact ih (ts j)
      cases f with
      | zero => rfl
      | succ =>
        change evalCode .succ (fun j=>evalTerm (expandFuel k (ts j)) x)=evalCode .succ (fun j=>evalTerm (ts j) x)
        rw [ha]
      | add =>
        change evalCode .add (fun j=>evalTerm (expandFuel k (ts j)) x)=evalCode .add (fun j=>evalTerm (ts j) x)
        rw [ha]
      | mul =>
        change evalCode .mul (fun j=>evalTerm (expandFuel k (ts j)) x)=evalCode .mul (fun j=>evalTerm (ts j) x)
        rw [ha]
      | len =>
        change evalCode .len (fun j=>evalTerm (expandFuel k (ts j)) x)=evalCode .len (fun j=>evalTerm (ts j) x)
        rw [ha]
      | msp =>
        change evalCode .msp (fun j=>evalTerm (expandFuel k (ts j)) x)=evalCode .msp (fun j=>evalTerm (ts j) x)
        rw [ha]
      | smash =>
        change evalCode .smash (fun j=>evalTerm (expandFuel k (ts j)) x)=evalCode .smash (fun j=>evalTerm (ts j) x)
        rw [ha]
      | compose body =>
        change evalTerm (expandFuel k (substTerm body (fun j=>expandFuel k (ts j)))) x=
          evalTerm body (fun j=>evalTerm (ts j) x)
        rw [ih,evalSubst,ha]
      | «notation» g h0 h1 b =>
        change evalTerm (if zeroTerm (expandFuel k (.app b (fun j=>expandFuel k (ts j)))) then zeroT n
          else .app (.notation g h0 h1 b) (fun j=>expandFuel k (ts j))) x=
          evalCode (.notation g h0 h1 b) (fun j=>evalTerm (ts j) x)
        split
        · rename_i hz
          have hzero := zeroTerm_sound (expandFuel k (.app b (fun j=>expandFuel k (ts j)))) hz x
          rw [ih] at hzero
          change evalCode b (fun j=>evalTerm (expandFuel k (ts j)) x)=0 at hzero
          rw [ha] at hzero
          have hbd := recValue_bound (evalCode g) (evalCode h0) (evalCode h1)
            (evalCode b) (tail (fun j=>evalTerm (ts j) x)) (evalTerm (ts 0) x)
          have hpt : push (evalTerm (ts 0) x) (tail (fun j=>evalTerm (ts j) x))=
            (fun j=>evalTerm (ts j) x) := by funext j; cases j using Fin.cases <;> rfl
          rw [hpt,hzero] at hbd
          change 0=recValue (evalCode g) (evalCode h0) (evalCode h1) (evalCode b)
            (tail (fun j=>evalTerm (ts j) x)) (evalTerm (ts 0) x)
          omega
        · change evalCode (.notation g h0 h1 b) (fun j=>evalTerm (expandFuel k (ts j)) x)=
            evalCode (.notation g h0 h1 b) (fun j=>evalTerm (ts j) x)
          rw [ha]

theorem expandedRedact {n : Nat} (fuel : Nat) (t : Term n) (x : Args n) :
    evalTerm t x=evalTerm (expandFuel fuel t) (redact (termDep (expandFuel fuel t)) x) :=
  (evalExpand fuel t x).symm.trans (actualTermRedact (expandFuel fuel t) x)

-- Concrete private x0 under a composed multiplier with caller-zero.
def mulCode : Code 2 := .compose (.app .mul (fun j=>.var j))
def privateMul : Term 1 := .app mulCode (Fin.cases (.var 0) (fun _=>zeroT 1))
theorem privateMulBefore : termDep privateMul 0=true := by decide
theorem privateMulAfter : termDep (expandFuel 2 privateMul) 0=false := by decide
theorem privateMulValue (x : Args 1) : evalTerm privateMul x=0 := by
  have h := expandedRedact 2 privateMul x
  rw [h]
  rfl

#print axioms evalSubst
#print axioms evalExpand
#print axioms expandedRedact
#print axioms privateMulBefore
#print axioms privateMulAfter
#print axioms privateMulValue
end R2113

namespace R2113
open ATG.BinaryPVFormation

def capCallerCode : Code 2 :=
  .notation (.compose (.var 0)) (.compose (.var 1)) (.compose (.var 0)) (.compose (.var 1))
def capCaller : Term 1 := .app capCallerCode (Fin.cases (.var 0) (fun _=>zeroT 1))
theorem capCallerBefore : termDep capCaller 0=true := by decide
theorem capCallerAfter : termDep (expandFuel 2 capCaller) 0=false := by decide

-- Exact finite-domain restriction semantics: only support coordinates need
-- coincide with a representative, unobserved arguments can differ.
theorem imageCover {n : Nat} (t : Term n) (possible : Args n → Prop)
    (cover : List (Args n))
    (covers : ∀ x, possible x → ∃ y∈cover,Agree (termDep t) x y) :
    ∀ x, possible x → ∃ y∈cover,evalTerm t x=evalTerm t y := by
  intro x hx
  obtain ⟨y,hy,ha⟩ := covers x hx
  exact ⟨y,hy,termDep_sound t x y ha⟩

#print axioms capCallerBefore
#print axioms capCallerAfter
#print axioms imageCover
end R2113
