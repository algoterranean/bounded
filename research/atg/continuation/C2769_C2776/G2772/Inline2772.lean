import Restriction2732
namespace ATG.G2772
open ATG.G2732

-- Copy any legal address-lookup DAG after a current source-state wire
-- prefix. Its input-address bits may be arbitrary previous wire values,
-- including earlier oracle-answer wires. No symbolic query guessing.
def copied (N z:Nat)(u:Wires)(inp:Nat→Nat)(rs:List Row):List Row := rowsFrom N u.length z inp 0 rs

theorem run_length (u:Wires)(rs:List Row):(run u rs).length=u.length+rs.length:=by
  induction rs generalizing u with
  | nil=>simp [run]
  | cons r rs ih=>change (run (gate u r) rs).length=_;rw [ih];simp [gate];omega

theorem copied_len (N z:Nat)(u:Wires)(inp:Nat→Nat)(rs:List Row):
    (copied N z u inp rs).length=rs.length:=by
  unfold copied
  generalize h:u.length=X
  have aux:∀ j,(rowsFrom N X z inp j rs).length=rs.length:=by
    intro j;induction rs generalizing j with
    | nil=>rfl
    | cons r rs ih=>cases r;simp [rowsFrom,ih]
  exact aux 0

theorem run_old (u:Wires)(rs:List Row)(i:Nat)(h:i<u.length):read (run u rs) i=read u i:=by
  induction rs generalizing u with
  | nil=>rfl
  | cons r rs ih=>
    change read (run (gate u r) rs) i=_
    rw [ih _ (by simp [gate];omega)]
    exact read_old _ _ _ h

theorem append_lookup_exact (v u:Wires)(z:Nat)(inp:Nat→Nat)(rs:List Row)
    (hz:z<u.length)(hb:read u z=false)(hr:∀ p<v.length,inp p<u.length)
    (h:∀ p<v.length,read v p=read u (inp p))(hn:0<rs.length):
    read (run u (copied v.length z u inp rs)) (u.length+rs.length-1)=
      read (run v rs) (v.length+rs.length-1) ∧
    (∀ i<u.length,read (run u (copied v.length z u inp rs)) i=read u i) ∧
    (run u (copied v.length z u inp rs)).length=u.length+rs.length:=by
  have h0:=initial v.length u.length z inp v u rfl rfl hz hb hr h
  refine ⟨(last_exact _ _ _ _ _ _ _ h0 hn).symm,?_,?_⟩
  · intro i hi;exact run_old _ _ _ hi
  · rw [run_length,copied_len]

-- Data-independent binary mux tree for literal prefix bits; indexing is
-- little endian, with high-address guard outside this tree.
def choose (s a b:Bool):Bool:=if s then a else b

def pairReduce (bit:Bool):List Bool→List Bool
  | []=>[]
  | [_]=>[]
  | a::b::xs=>choose bit b a::pairReduce bit xs

theorem reduce_length (bs:List Bool)(bit:Bool):(pairReduce bit bs).length=bs.length/2:=by
  match bs with
  | []=>rfl
  | [_]=>simp [pairReduce]
  | a::b::bs=>simp [pairReduce,reduce_length bs bit];omega
termination_by bs.length

-- Cost recurrence: each lookup implementation is copied ONCE per
-- syntactic query node; output fanout does not multiply its cost.
def cost (base:Nat)(qs:List (Nat×Nat)):Nat:=base+(qs.map (fun p=>p.1*p.2)).sum

theorem cost_bound (base B C:Nat)(qs:List (Nat×Nat))(hb:base≤B)
    (h:∀ p∈qs,p.1*p.2≤C):cost base qs≤B+qs.length*C:=by
  have aux:(qs.map (fun p=>p.1*p.2)).sum≤qs.length*C:=by
    induction qs with
    | nil=>simp
    | cons p ps ih=>
      have hp:=h p (by simp)
      have hh:=ih (fun r hr=>h r (by simp [hr]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul];omega
  unfold cost;omega

theorem exponent_product (N a b M:Nat)(hn:1≤N)(ha:a+b≤M):N^a*N^b≤N^M:=by
  rw [←Nat.pow_add];exact Nat.pow_le_pow_right hn ha

#print axioms copied_len
#print axioms run_old
#print axioms append_lookup_exact
#print axioms reduce_length
#print axioms cost_bound
#print axioms exponent_product
end ATG.G2772
