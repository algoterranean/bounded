import PaperIVCNFQuotient1078
import PaperIVSeries1082Word
namespace ATG.PaperIVCoordinate1087
open ATG.PaperIVCoordinate1077 ATG.PaperIVSeries1082.Word ATG.BinaryPVCut

structure Query where
  depth : Nat
  target : Nat
  weights : List Nat
  deriving DecidableEq, Repr

def valid (d : Nat) (q : Query) : Bool :=
  decide (q.target < d^q.depth ∧ q.weights.sum < d^q.depth)

-- Each unary header ends with a false bit. Words are little endian,
-- including leading zero padding. Number of weights is explicit.
def unary (n : Nat) : List Bool := List.replicate n true ++ [false]

def readUnary : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::xs => some (0,xs)
  | true::xs => (readUnary xs).map fun z => (z.1+1,z.2)

theorem readUnary_encode (n : Nat) (xs : List Bool) :
    readUnary (unary n ++ xs) = some (n,xs) := by
  induction n with
  | zero => simp [unary,readUnary]
  | succ n ih =>
    unfold unary at *
    simp only [List.replicate_succ,List.cons_append,readUnary]
    rw [ih]
    rfl

-- Parse exactly a prescribed number of width-k words; no trailing data
-- is accepted by decode.
def readWords : Nat → Nat → List Bool → Option (List Nat)
  | _,0,xs => if xs.isEmpty then some [] else none
  | k,s+1,xs => if k ≤ xs.length then
      (readWords k s (xs.drop k)).map fun ys => decodeBits (xs.take k)::ys
    else none

def encode (k : Nat) (q : Query) : List Bool :=
  unary q.depth ++ unary k ++ unary q.weights.length ++
    word k q.target ++ q.weights.flatMap (word k)

def decode (xs : List Bool) : Option Query := do
  let (N,xs) ← readUnary xs
  let (k,xs) ← readUnary xs
  let (s,xs) ← readUnary xs
  let vals ← readWords k (s+1) xs
  match vals with
  | b::ws => some ⟨N,b,ws⟩
  | [] => none

theorem readWords_encode (k : Nat) (ws : List Nat) (h : ∀ x∈ws, x<2^k) :
    readWords k ws.length (ws.flatMap (word k)) = some ws := by
  induction ws with
  | nil => simp [readWords]
  | cons w ws ih =>
    simp only [List.length_cons,List.flatMap_cons,readWords]
    have hk : k ≤ (word k w ++ ws.flatMap (word k)).length := by simp [word_length]
    have ht : (word k w ++ ws.flatMap (word k)).take k = word k w := by
      simpa [word_length] using (List.take_length_add_append (l₁ := word k w) (l₂ := ws.flatMap (word k)) 0)
    have hd : (word k w ++ ws.flatMap (word k)).drop k = ws.flatMap (word k) := by
      simpa [word_length] using (List.drop_length_add_append (l₁ := word k w) (l₂ := ws.flatMap (word k)) 0)
    rw [if_pos hk,ht,hd,ih (fun x hx => h x (by simp [hx])),
      decode_word_exact k w (h w (by simp))]
    rfl

theorem decode_encode (k : Nat) (q : Query)
    (hb : q.target < 2^k) (hw : ∀ w∈q.weights,w<2^k) :
    decode (encode k q) = some q := by
  unfold decode encode
  have h := readWords_encode k (q.target::q.weights) (by
    intro x hx
    rcases List.mem_cons.mp hx with hx|hx
    · rwa [hx]
    · exact hw x hx)
  simp only [List.length_cons,List.flatMap_cons] at h
  simp [List.append_assoc,readUnary_encode,h]

theorem flat_length (k : Nat) (ws : List Nat) :
    (ws.flatMap (word k)).length = ws.length*k := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [word_length,ih,Nat.add_mul,Nat.add_comm]

theorem encode_length (k : Nat) (q : Query) :
    (encode k q).length = q.depth+k+q.weights.length+3+k+q.weights.length*k := by
  simp only [encode,unary,List.length_append,List.length_replicate,
    List.length_singleton,word_length,flat_length]
  omega

def cnfQuery {n m : Nat} (F : CNF3 n m) : Query :=
  ⟨4*(n+m)+1,digitCode (targetDigits n m),literalWeights F⟩
def cnfBits {n m : Nat} (F : CNF3 n m) : List Bool :=
  encode (4*(n+m)+1) (cnfQuery F)

theorem cnfQuery_valid {n m : Nat} (F : CNF3 n m) (d : Nat) (hd : 2≤d) :
    valid d (cnfQuery F) = true := by
  have hh := no_wrap_degree F
  have hl : extensionDegree n m ≤ d^(4*(n+m)+1) :=
    Nat.pow_le_pow_left hd _
  simp only [valid,decide_eq_true_eq,cnfQuery]
  exact ⟨hh.2.trans_le hl,hh.1.trans_le hl⟩

theorem cnfBits_decode {n m : Nat} (F : CNF3 n m) :
    decode (cnfBits F) = some (cnfQuery F) := by
  apply decode_encode
  · exact (no_wrap_degree F).2
  · intro w hw
    have h := List.single_le_sum (l := (literalWeights F)) (by simp) w hw
    exact h.trans_lt (no_wrap_degree F).1

theorem cnfBits_length {n m : Nat} (F : CNF3 n m) :
    (cnfBits F).length = 8*(n+m)^2+16*(n+m)+6 := by
  simp [cnfBits,encode_length,cnfQuery,literalWeights]
  ring

#print axioms readUnary_encode
#print axioms readWords_encode
#print axioms decode_encode
#print axioms flat_length
#print axioms encode_length
#print axioms cnfQuery_valid
#print axioms cnfBits_decode
#print axioms cnfBits_length
end ATG.PaperIVCoordinate1087
