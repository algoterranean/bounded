import PaperIIConePack

/-! Explicit all-word enumeration for PCM. No arbitrary partial program
enumeration is invoked to identify a clocked descriptor. Its ordinal
is a finite binary-word tree number: false/true cons have codes 2n+1
and 2n+2. Unary ordinal r in the certificate allows r bounded steps
to recover the literal descriptor without a slow enumeration oracle.
A separate ordinary learner discovers conflict and numeric events. -/
namespace ATG.PaperII.PCMEnum
open ConePack

def wordCode : Word → Nat
  | [] => 0
  | false::w => 2*wordCode w+1
  | true::w => 2*wordCode w+2

def decodeFuel : Nat → Nat → Word
  | 0,_ => []
  | k+1,n =>
      if n=0 then [] else
        let v := n-1
        (v % 2 == 1) :: decodeFuel k (v/2)

def wordAt (n : Nat) : Word := decodeFuel n n

theorem wordCode_ge (w : Word) : w.length ≤ wordCode w := by
  induction w with
  | nil => decide
  | cons b w ih => cases b <;> simp [wordCode] <;> omega

theorem decodeFuel_complete (w : Word) (k : Nat) (hk : w.length ≤ k) :
    decodeFuel k (wordCode w) = w := by
  induction w generalizing k with
  | nil => cases k <;> simp [decodeFuel,wordCode]
  | cons b w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hkw : w.length ≤ k := by simp at hk; omega
      cases b with
      | false =>
        have h0 : 2*wordCode w+1-1 = 2*wordCode w := by omega
        have hdiv : (2*wordCode w)/2 = wordCode w := by omega
        have hmod : (2*wordCode w)%2 = 0 := by omega
        simp [wordCode,decodeFuel,h0,hdiv,hmod,ih k hkw]
      | true =>
        have h0 : 2*wordCode w+2-1 = 2*wordCode w+1 := by omega
        have hdiv : (2*wordCode w+1)/2 = wordCode w := by omega
        have hmod : (2*wordCode w+1)%2 = 1 := by omega
        simp [wordCode,decodeFuel,h0,hdiv,hmod,ih k hkw]

theorem wordAt_complete (w : Word) : wordAt (wordCode w) = w :=
  decodeFuel_complete w _ (wordCode_ge w)

theorem decodeFuel_inverse (k n : Nat) (hn : n ≤ k) :
    wordCode (decodeFuel k n) = n := by
  induction k generalizing n with
  | zero =>
    have : n=0 := by omega
    subst n
    rfl
  | succ k ih =>
    by_cases hz : n=0
    · simp [hz,decodeFuel,wordCode]
    · have hk : (n-1)/2 ≤ k := by omega
      rw [decodeFuel,if_neg hz]
      have h := ih ((n-1)/2) hk
      by_cases hm : (n-1)%2=1
      · simp [hm,wordCode,h]
        omega
      · have hm' : (n-1)%2=0 := by omega
        simp [hm',wordCode,h]
        omega

theorem wordAt_inverse (n : Nat) : wordCode (wordAt n) = n :=
  decodeFuel_inverse n n (by omega)

theorem decodeFuel_length (k n : Nat) : (decodeFuel k n).length ≤ k := by
  induction k generalizing n with
  | zero => simp [decodeFuel]
  | succ k ih =>
    unfold decodeFuel
    split
    · simp
    · simp only [List.length_cons]
      have := ih ((n-1)/2)
      omega

theorem wordAt_length (n : Nat) : (wordAt n).length ≤ n := decodeFuel_length n n

structure Routine where
  code : Word
  degreeWord : Word
  deriving DecidableEq

def Routine.degree (r : Routine) : Nat := r.degreeWord.length+1

def encodeRoutine (r : Routine) : Word := encode [r.code,r.degreeWord]
def decodeRoutine (w : Word) : Option Routine := do
  match ← decode w with
  | [code,d] => some ⟨code,d⟩
  | _ => none

theorem decodeRoutine_complete (r : Routine) :
    decodeRoutine (encodeRoutine r) = some r := by
  cases r
  simp [encodeRoutine,decodeRoutine,decode_complete,Bind.bind,Option.bind]

def defaultRoutine : Routine := ⟨[],[]⟩

def routineAt (j : Nat) : Routine := (decodeRoutine (wordAt j)).getD defaultRoutine

theorem routineAt_surjective (r : Routine) :
    routineAt (wordCode (encodeRoutine r)) = r := by
  simp [routineAt,wordAt_complete,decodeRoutine_complete]

structure Spec where
  S : Routine
  Q : Routine
  bCode : Nat
  deriving DecidableEq

-- bCode is the literal ordinal of a Mathlib partial recursive code;
-- represent it as a raw word, not a unary string of astronomical length.
def encodeSpec (r : Spec) : Word :=
  encode [encodeRoutine r.S,encodeRoutine r.Q,wordAt r.bCode]

def decodeSpec (w : Word) : Option (Routine × Routine × Word) := do
  match ← decode w with
  | [s,q,b] => do
    let S ← decodeRoutine s
    let Q ← decodeRoutine q
    some (S,Q,b)
  | _ => none

def specAt (j : Nat) : Routine × Routine × Word :=
  (decodeSpec (wordAt j)).getD (defaultRoutine,defaultRoutine,[])

theorem specAt_surjective (S Q : Routine) (b : Word) :
    specAt (wordCode (encode [encodeRoutine S,encodeRoutine Q,b])) = (S,Q,b) := by
  simp [specAt,wordAt_complete,decodeSpec,decode_complete,decodeRoutine_complete,Bind.bind,Option.bind]

#print axioms wordCode_ge
#print axioms decodeFuel_complete
#print axioms wordAt_complete
#print axioms wordAt_inverse
#print axioms wordAt_length
#print axioms decodeRoutine_complete
#print axioms routineAt_surjective
#print axioms specAt_surjective
end ATG.PaperII.PCMEnum
