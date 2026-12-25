import PaperIIConeNative

/-! A genuine length-delimited single raw word for a finite list.
Each pair frame is the actual mark-preserving PaperII pair code.
Fuel is literal input length, never a claimed number of entries. -/
namespace ATG.PaperII.ConePack
open RawParser ConeNative

def encode : List Word → Word
  | [] => [true]
  | w::ws => pairEncode w (encode ws)

def readFuel : Nat → Word → Option (List Word)
  | 0,_ => none
  | n+1,w =>
    if w = [true] then some []
    else do
      let (a,tail) ← readPair w
      let ws ← readFuel n tail
      pure (a::ws)

def decode (w : Word) : Option (List Word) := readFuel w.length w

theorem encode_cons_length (w : Word) (ws : List Word) :
    (encode (w::ws)).length = 2*w.length + (encode ws).length + 2 := by
  simp [encode,pairEncode]
  omega

theorem encode_ge (ws : List Word) : ws.length+1 ≤ (encode ws).length := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    rw [encode_cons_length]
    simp only [List.length_cons]
    omega

theorem encode_exact (ws : List Word) :
    (encode ws).length = 2*(ws.map List.length).sum+2*ws.length+1 := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    rw [encode_cons_length,ih]
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

theorem readFuel_complete (ws : List Word) (n : Nat)
    (hn : ws.length < n) : readFuel n (encode ws) = some ws := by
  induction ws generalizing n with
  | nil =>
    cases n with
    | zero => simp at hn
    | succ n => simp [readFuel,encode]
  | cons w ws ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hne : encode (w::ws) ≠ [true] := by
        intro h
        have hl := congrArg List.length h
        rw [encode_cons_length] at hl
        simp at hl
      rw [readFuel,if_neg hne]
      rw [encode,readPair_complete]
      simp [ih n (by simp only [List.length_cons] at hn; omega)]

theorem readFuel_sound (n : Nat) (w : Word) (ws : List Word)
    (h : readFuel n w = some ws) : encode ws = w := by
  induction n generalizing w ws with
  | zero => simp [readFuel] at h
  | succ n ih =>
    unfold readFuel at h
    split at h
    · rename_i he
      cases h
      simpa [encode] using he.symm
    · cases hp : readPair w with
      | none => simp [hp] at h
      | some p =>
        rcases p with ⟨a,tail⟩
        simp only [hp] at h
        cases ht : readFuel n tail with
        | none => simp [ht] at h
        | some zs =>
          simp [ht] at h
          subst ws
          rw [encode,ih tail zs ht,readPair_sound hp]

theorem decode_complete (ws : List Word) : decode (encode ws) = some ws :=
  readFuel_complete ws _ (by have := encode_ge ws; omega)

theorem decode_sound (w : Word) (ws : List Word)
    (h : decode w = some ws) : encode ws = w :=
  readFuel_sound _ _ _ h

theorem encode_injective : Function.Injective encode := by
  intro u v h
  have hc := congrArg decode h
  simpa [decode_complete] using hc

def Dword (z : Word) : Word := D ((decode z).getD [])
def slot (z : Word) (i : Nat) : Option Word := ((decode z).getD [])[i]?
def extractWord (z w : Word) : Option (Nat × Word) := extract ((decode z).getD []) w
def embedWord (z : Word) (i : Nat) (w : Word) : Word := embed ((decode z).getD []) i w

theorem Dword_complete (ws : List Word) : Dword (encode ws) = D ws := by
  simp [Dword,decode_complete]

theorem Dword_extract (z w : Word) (h : verify (Dword z) w = true) :
    ∃ i f b, extractWord z w = some (i,b) ∧ slot z i = some f ∧ verify f b = true :=
  extract_correct _ _ h

theorem Dword_embed (z : Word) (i : Nat) (f w : Word)
    (hs : slot z i = some f) (hw : verify f w = true) :
    verify (Dword z) (embedWord z i w) = true :=
  embed_correct _ _ _ _ hs hw

#print axioms encode_exact
#print axioms readFuel_complete
#print axioms readFuel_sound
#print axioms decode_complete
#print axioms decode_sound
#print axioms encode_injective
#print axioms Dword_complete
#print axioms Dword_extract
#print axioms Dword_embed
end ATG.PaperII.ConePack
