import PaperII
namespace ATG.G2580.Raw
open ATG.PaperII

def body (f : CNF) : Word := (f.map encodeClause).flatten

theorem body_append (f g : CNF) : body (f++g)=body f++body g := by
  simp [body,List.map_append]

theorem literal_len (l : Literal) :
    (encodeLiteral l).length=3*l.zeroBasedName+9 := by
  rw [RawParser.literal_length]
  omega

theorem literal_stream_len (c : List Literal) :
    (c.map encodeLiteral).flatten.length =
      9*c.length + 3*(c.map Literal.zeroBasedName).sum := by
  induction c with
  | nil => simp
  | cons l c ih =>
    simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,List.sum_cons]
    rw [literal_len,ih]
    omega

theorem clause_len (c : List Literal) :
    (encodeClause c).length=6+9*c.length+3*(c.map Literal.zeroBasedName).sum := by
  unfold encodeClause
  simp only [List.length_append]
  rw [literal_stream_len]
  simp [tokenOpen,tokenClose]
  omega

/-- The actual raw bit at a certified clause boundary plus offset is
that clause's actual unary-token bit; previous clauses not expanded
by the indexed reader. -/
theorem boundary_bit (pre suf : CNF) (c : List Literal) (i : Nat)
    (hi : i<(encodeClause c).length) :
    (encodeCNF (pre++c::suf))[(body pre).length+i]?=(encodeClause c)[i]? := by
  change (body (pre++c::suf)++[true])[(body pre).length+i]?=_
  rw [body_append]
  change ((body pre++(encodeClause c++body suf))++[true])[(body pre).length+i]?=_
  rw [List.append_assoc,List.getElem?_append_right (by omega)]
  have he : (body pre).length+i-(body pre).length=i := by omega
  rw [he,List.append_assoc,List.getElem?_append_left hi]

#print axioms literal_len
#print axioms literal_stream_len
#print axioms clause_len
#print axioms boundary_bit
end ATG.G2580.Raw
