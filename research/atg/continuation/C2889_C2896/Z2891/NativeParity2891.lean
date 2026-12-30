import PaperII
namespace Z2891
open ATG.PaperII

-- Actual three-edge odd/even parity clauses, no auxiliary variables.
def vclauses (x y z : Nat) (q:Bool):CNF :=
  if q then
    [[⟨x,true⟩,⟨y,true⟩,⟨z,true⟩],
     [⟨x,true⟩,⟨y,false⟩,⟨z,false⟩],
     [⟨x,false⟩,⟨y,true⟩,⟨z,false⟩],
     [⟨x,false⟩,⟨y,false⟩,⟨z,true⟩]]
  else
    [[⟨x,false⟩,⟨y,true⟩,⟨z,true⟩],
     [⟨x,true⟩,⟨y,false⟩,⟨z,true⟩],
     [⟨x,true⟩,⟨y,true⟩,⟨z,false⟩],
     [⟨x,false⟩,⟨y,false⟩,⟨z,false⟩]]

theorem vclauses_count (x y z:Nat) (q:Bool) :
    (vclauses x y z q).length=4 := by cases q <;> rfl

theorem vclauses_width (x y z:Nat) (q:Bool) (c:List Literal)
    (hc:c∈vclauses x y z q): c.length=3 := by
  cases q <;> simp [vclauses] at hc <;>
    rcases hc with h|h|h|h <;> subst c <;> rfl

theorem vclauses_names (x y z:Nat) (q:Bool) (c:List Literal)
    (hc:c∈vclauses x y z q):
    c.map Literal.zeroBasedName=[x,y,z] := by
  cases q <;> simp [vclauses] at hc <;>
    rcases hc with h|h|h|h <;> subst c <;> rfl

theorem vclauses_exact (x y z:Nat) (q:Bool) (a:Word)
    (A B C:Bool) (hx:a[x]?=some A) (hy:a[y]?=some B) (hz:a[z]?=some C):
    (vclauses x y z q).all (fun c=>c.any (litTrue a))=(Bool.xor (Bool.xor A B) C == q) := by
  cases q <;> cases A <;> cases B <;> cases C <;>
    simp [vclauses,litTrue,hx,hy,hz]

theorem literal_cost (l:Literal):
    (encodeLiteral l).length=3*l.zeroBasedName+9 := by
  cases l with
  | mk i b =>
    cases b <;> simp [encodeLiteral,tokenPos,tokenNeg,tokenStroke,tokenEnd,List.length_flatten] <;> omega

theorem clause3_cost (x y z:Nat)(a b c:Bool):
    (encodeClause [⟨x,a⟩,⟨y,b⟩,⟨z,c⟩]).length=3*(x+y+z)+33 := by
  simp [encodeClause,tokenOpen,tokenClose,literal_cost]
  omega

theorem vertex_wire_cost (x y z:Nat)(q:Bool):
    ((vclauses x y z q).map encodeClause).flatten.length=12*(x+y+z)+132 := by
  cases q <;> simp [vclauses,clause3_cost] <;> omega

#print axioms vclauses_count
#print axioms vclauses_width
#print axioms vclauses_names
#print axioms vclauses_exact
#print axioms literal_cost
#print axioms clause3_cost
#print axioms vertex_wire_cost
end Z2891
