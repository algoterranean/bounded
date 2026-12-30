import PaperII
namespace ATG.PaperII.GateLower2838

/-- Exact no-good clauses for one binary Boolean gate with original variable
indices. Output may be a genuine extension atom in the surrounding EF proof. -/
def row (x y z : Nat) (g : Bool→Bool→Bool) (u v : Bool) : List Literal :=
  [⟨x,!u⟩,⟨y,!v⟩,⟨z,g u v⟩]
def rows (x y z : Nat) (g : Bool→Bool→Bool) : CNF :=
  [row x y z g false false,row x y z g false true,
   row x y z g true false,row x y z g true true]
def satAt (f : CNF) (a : Word) : Bool := f.all (fun c=>c.any (litTrue a))

theorem gateRows_exact (x y z : Nat) (g : Bool→Bool→Bool)
    (a : Word) (u v w : Bool) (hx:a[x]?=some u) (hy:a[y]?=some v) (hz:a[z]?=some w) :
    satAt (rows x y z g) a=true ↔ w=g u v := by
  cases u <;> cases v <;> simp [rows,row,satAt,litTrue,hx,hy,hz]

theorem native_rows_exact (x y z : Nat) (g : Bool→Bool→Bool)
    (a : Word) (u v w : Bool) (hx:a[x]?=some u) (hy:a[y]?=some v) (hz:a[z]?=some w)
    (hlen:a.length=formulaWidth (rows x y z g)) :
    semanticVerify (rows x y z g) a=true ↔ w=g u v := by
  simpa [semanticVerify,hlen,satAt] using gateRows_exact x y z g a u v w hx hy hz

theorem native_gate_lift (x y z : Nat) (g : Bool→Bool→Bool)
    (a : Word) (u v w : Bool) (hx:a[x]?=some u) (hy:a[y]?=some v) (hz:a[z]?=some w)
    (hlen:a.length=formulaWidth (rows x y z g)) (h:w=g u v) :
    RawParser.verify (encodeCNF (rows x y z g)) (a++[true])=true :=
  (RawParser.verify_iff _ _).mpr
    ⟨a,rfl,rows x y z g,rfl,(native_rows_exact x y z g a u v w hx hy hz hlen).mpr h⟩

theorem satAt_append (f h : CNF) (a : Word) :
    satAt (f++h) a = (satAt f a && satAt h a) := by
  simp [satAt,List.all_append]

/-- Exact unit forcing on the actual old literal grammar. -/
theorem force_output (z : Nat) (a : Word) (w : Bool) (hz:a[z]?=some w)
    (f : CNF) :
    satAt (f++[[⟨z,true⟩]]) a=true ↔ satAt f a=true ∧ w=true := by
  rw [satAt_append]
  simp [satAt,litTrue,hz]

#print axioms gateRows_exact
#print axioms native_rows_exact
#print axioms native_gate_lift
#print axioms satAt_append
#print axioms force_output
end ATG.PaperII.GateLower2838
