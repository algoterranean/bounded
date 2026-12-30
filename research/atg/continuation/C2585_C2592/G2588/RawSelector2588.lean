import PaperII
namespace ATG.G2588.Raw
open ATG.PaperII
def shift (l : Literal) : Literal := ⟨l.zeroBasedName+1,l.positive⟩
def guard (c : List Literal) : List Literal := ⟨0,true⟩ :: c.map shift
def lift (g : CNF) (W : Nat) : CNF := g.map guard ++ [[⟨W-1,true⟩,⟨W-1,false⟩]]
def body (g : CNF) := (g.map encodeClause).flatten
theorem shift_len (l : Literal) : (encodeLiteral (shift l)).length=(encodeLiteral l).length+3 := by
  rw [RawParser.literal_length,RawParser.literal_length]
  simp [shift]; omega
theorem stream_shift (c : List Literal) :
    ((c.map shift).map encodeLiteral).flatten.length =
    (c.map encodeLiteral).flatten.length+3*c.length := by
  induction c with
  | nil => simp
  | cons a c ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
    rw [shift_len,ih]; omega
theorem guard_len (c : List Literal) :
    (encodeClause (guard c)).length = (encodeClause c).length+9+3*c.length := by
  unfold guard encodeClause
  simp only [List.map_cons,List.flatten_cons,List.length_append]
  rw [stream_shift]
  simp [tokenOpen,tokenClose,encodeLiteral,tokenPos,tokenStroke,tokenEnd]
  omega
theorem body_guard_bound (g : CNF) :
    (body (g.map guard)).length≤3*(body g).length := by
  induction g with
  | nil => simp [body]
  | cons c g ih =>
    simp only [body,List.map_cons,List.flatten_cons,List.length_append] at *
    rw [guard_len]
    have h : 9*c.length≤(c.map encodeLiteral).flatten.length := by
      induction c with
      | nil => simp
      | cons l c ih =>
        simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons]
        rw [RawParser.literal_length]; omega
    have h2 : (encodeClause c).length=6+(c.map encodeLiteral).flatten.length := by
      simp [encodeClause,tokenOpen,tokenClose]; omega
    omega
theorem lift_bound (g : CNF) (W : Nat) (hW : 1≤W) :
    (encodeCNF (lift g W)).length+2 ≤ 3*(encodeCNF g).length+6*W+20 := by
  have h := body_guard_bound g
  have hp : (encodeClause [⟨W-1,true⟩,⟨W-1,false⟩]).length≤6*W+18 := by
    simp only [encodeClause,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil]
    rw [RawParser.literal_length,RawParser.literal_length]
    simp [tokenOpen,tokenClose]
    omega
  simp only [lift,encodeCNF,List.map_append,List.flatten_append,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.length_append,List.length_nil,List.length_cons] 
  simp only [body] at h
  omega
#print axioms shift_len
#print axioms lift_bound
end ATG.G2588.Raw
