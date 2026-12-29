namespace R2129
open ATG.BinaryPVFormation R2121

def oneT {n : Nat} : Term n := .app .succ (fun _ => .app .zero Fin.elim0)

-- Earlier raw/challenge expressions already lifted into the current
-- context, with code and unary clock occupying two exact public slots.
structure Prior (p k : Nat) where
  e : Fin p
  u : Fin p
  raw : Fin k → Term (p+k)
  challenge : Fin k → Term (p+k)

def qargs {p k : Nat} (P : Prior p k) (j : Fin k) : Fin 5 → Term (p+k) :=
  fun i => if i=0 then .var (Fin.castAdd k P.e) else if i=1 then .var (Fin.castAdd k P.u) else
    if i=2 then P.raw j else if i=3 then P.challenge j else .var (Fin.natAdd p j)
def qtest {p k : Nat} (q : Code 5) (P : Prior p k) (j : Fin k) : Term (p+k) :=
  .app q (qargs P j)
def Passing {p k} (q : Code 5) (P : Prior p k) (u : Args p) (z : Args k) : Prop :=
  ∀ j, evalTerm (qtest q P j) (origEnv u z)=1

-- Q guard leaves expand to the actual earlier query and actual packet.
-- No matching on an arbitrary similar-looking call or altered arguments.
inductive Guarded (p k : Nat) where
 | base : Template p k → Guarded p k
 | check : Fin k → Guarded p k
 | guardZero : Fin k → Guarded p k
 | call {n : Nat} : Code n → (Fin n→Guarded p k) → Guarded p k

def source {p k : Nat} (q : Code 5) (P : Prior p k) : Guarded p k → Term (p+k)
 | .base t => orig t
 | .check j => qtest q P j
 | .guardZero j => unary parityCode (unary .succ (qtest q P j))
 | .call f ts => .app f (fun i=>source q P (ts i))

def erase {p k : Nat} : Guarded p k → Template p k
 | .base t => t
 | .check _ => .call .succ (fun _=>.call .zero Fin.elim0)
 | .guardZero _ => .call .zero Fin.elim0
 | .call f ts => .call f (fun i=>erase (ts i))

theorem prefixExact {p k : Nat} (q : Code 5) (P : Prior p k)
    (u : Args p) (z : Args k) (h : Passing q P u z) :
    (t : Guarded p k) → evalTerm (source q P t) (origEnv u z)=
      evalTerm (orig (erase t)) (origEnv u z)
 | .base _ => rfl
 | .check j => h j
 | .guardZero j => by
   change ev1 parityCode (evalTerm (qtest q P j) (origEnv u z)+1)=0
   rw [h j,parityExact]
 | .call f ts => by
   change evalCode f (fun i=>evalTerm (source q P (ts i)) (origEnv u z))=
     evalCode f (fun i=>evalTerm (orig (erase (ts i))) (origEnv u z))
   congr 1
   funext i
   exact prefixExact q P u z h (ts i)

theorem guardedForecast {p k : Nat} (q : Code 5) (P : Prior p k)
    (u : Args p) (z : Args k) (h : Passing q P u z)
    (fuel : Nat) (t : Guarded p k)
    (hd : ∀ i : Fin k, R2113.termDep (R2113.expandFuel fuel (compact (erase t))) (packetI i)=false) :
    evalTerm (source q P t) (origEnv u z)=
      forecast fuel (erase t) u (fun i=>ev1 signCode (z i)) (fun i=>ev1 assignmentCode (z i)) := by
  rw [prefixExact q P u z h t]
  exact forecastExact fuel (erase t) u z hd

-- Semantic identity of the checker supplied to the compiler is separate
-- from the AST matching.  This is the exact numeric five-argument order.
theorem checkAdapter {p k} (q : Code 5) (P : Prior p k)
    (Q : Nat→Nat→Nat→Nat→Nat→Bool)
    (eqQ : ∀ v : Args 5, evalCode q v = if Q (v 0) (v 1) (v 2) (v 3) (v 4) then 1 else 0)
    (u : Args p) (z : Args k)
    (h : ∀ j, Q (u P.e) (u P.u) (evalTerm (P.raw j) (origEnv u z))
      (evalTerm (P.challenge j) (origEnv u z)) (z j)=true) : Passing q P u z := by
  intro j
  unfold qtest
  rw [evalTerm,eqQ]
  have hj := h j
  simp [qargs,evalTerm,origEnv,Fin.addCases_left,Fin.addCases_right,hj]

-- A nontrivial example: the exact Q test is not syntactically dead,
-- but its use as a Boolean-complement selector makes private access dead
-- after proved prefix redaction. msp(private, huge shift) is *not*
-- claimed zero here; we use multiplication by an actual zero computed
-- from parity of the literal 2 = 1+Q.
def zeroWhenPassing : Guarded 2 1 :=
  .guardZero 0
def gatedPrivate : Guarded 2 1 :=
  .call .mul (Fin.cases (.base (.packet 0)) (fun _=>zeroWhenPassing))
def guardedDemo : Guarded 2 1 :=
  .call .add (Fin.cases (.base (.sign 0)) (fun _=>gatedPrivate))

theorem demoPrivateFree : R2113.termDep (R2113.expandFuel 4 (compact (erase guardedDemo))) (packetI 0)=false := by decide

theorem demoForecast (q : Code 5) (P : Prior 2 1) (u : Args 2) (z : Args 1) (h : Passing q P u z) :
    evalTerm (source q P guardedDemo) (origEnv u z)=forecast 4 (erase guardedDemo) u
      (fun i=>ev1 signCode (z i)) (fun i=>ev1 assignmentCode (z i)) := by
  apply guardedForecast q P u z h
  intro i
  have hi : i=0 := by apply Fin.ext; omega
  rw [hi]
  exact demoPrivateFree

#print axioms demoPrivateFree
#print axioms demoForecast
#print axioms prefixExact
#print axioms guardedForecast
#print axioms checkAdapter

-- A finite ordinary source has genuinely shorter earlier contexts.
-- Generate lifted exact prior queries rather than trusting an arbitrary
-- user-supplied list of terms in the whole current context.
def weakenTerm {a b : Nat} (h : a≤b) : Term a → Term b
 | .var i => .var (Fin.castLE h i)
 | .app f ts => .app f (fun i=>weakenTerm h (ts i))
theorem weakenExact {a b : Nat} (h : a≤b) :
    (T : Term a) → ∀ x : Args b, evalTerm (weakenTerm h T) x =
        evalTerm T (fun i=>x (Fin.castLE h i))
 | .var _,_ => rfl
 | .app f ts,x => by
   change evalCode f (fun i=>evalTerm (weakenTerm h (ts i)) x)=
     evalCode f (fun i=>evalTerm (ts i) (fun j=>x (Fin.castLE h j)))
   congr 1
   funext i
   exact weakenExact h (ts i) x

def stageBound {p k : Nat} (j : Fin k) : p+j.val≤p+k := by omega
def prefixZ {k : Nat} (j : Fin k) (z : Args k) : Args j.val :=
  fun i=>z (Fin.castLE (by omega) i)
theorem prefixEnv {p k} (j : Fin k) (u : Args p) (z : Args k) :
    (fun i : Fin (p+j.val)=>origEnv u z (Fin.castLE (stageBound j) i))=
      origEnv u (prefixZ j z) := by
  funext i
  cases i using Fin.addCases with
  | left i =>
    have hi : Fin.castLE (stageBound j) (Fin.castAdd j.val i)=Fin.castAdd k i := by
      apply Fin.ext; rfl
    rw [hi]
    simp [origEnv,Fin.addCases_left]
  | right i =>
    have hi : Fin.castLE (stageBound j) (Fin.natAdd p i)=Fin.natAdd p (Fin.castLE (by omega) i : Fin k) := by
      apply Fin.ext; rfl
    rw [hi]
    simp [origEnv,prefixZ,Fin.addCases_right]

def fromStages {p k : Nat} (e d : Fin p)
    (F w : (j : Fin k) → Term (p+j.val)) : Prior p k :=
  ⟨e,d,fun j=>weakenTerm (stageBound j) (F j),fun j=>weakenTerm (stageBound j) (w j)⟩

theorem realPrefixPassing {p k} (q : Code 5) (e d : Fin p)
    (F w : (j : Fin k)→Term (p+j.val))
    (Q : Nat→Nat→Nat→Nat→Nat→Bool)
    (eqQ : ∀ v : Args 5, evalCode q v = if Q (v 0) (v 1) (v 2) (v 3) (v 4) then 1 else 0)
    (u : Args p) (z : Args k)
    (h : ∀ j, Q (u e) (u d) (evalTerm (F j) (origEnv u (prefixZ j z)))
      (evalTerm (w j) (origEnv u (prefixZ j z))) (z j)=true) :
    Passing q (fromStages e d F w) u z := by
  apply checkAdapter _ _ Q eqQ
  intro j
  change Q (u e) (u d) (evalTerm (weakenTerm (stageBound j) (F j)) (origEnv u z))
    (evalTerm (weakenTerm (stageBound j) (w j)) (origEnv u z)) (z j)=true
  rw [weakenExact,prefixEnv,weakenExact,prefixEnv]
  exact h j

#print axioms weakenExact
#print axioms prefixEnv
#print axioms realPrefixPassing

end R2129
