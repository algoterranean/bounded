import Std
namespace ATG.G2732.Menu

/-- Selector concatenation of fixed-width truth tables, absent selectors zero. -/
def mux (M:Nat)(tables:List (Nat→Bool))(j:Nat):Bool:=
  ((tables[j/M]?).getD (fun _=>false)) (j%M)

theorem address (M i x:Nat)(hm:0<M)(hx:x<M):
    (i*M+x)/M=i ∧ (i*M+x)%M=x:=by
  constructor
  · rw [Nat.mul_comm i M,Nat.mul_add_div hm,Nat.div_eq_of_lt hx,Nat.add_zero]
  · rw [Nat.mul_comm i M,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hx]

theorem mux_extract (M i x:Nat)(hm:0<M)(hx:x<M)(ts:List (Nat→Bool))(hi:i<ts.length):
    mux M ts (i*M+x)=ts[i] x:=by
  obtain ⟨ha,hb⟩:=address M i x hm hx
  simp [mux,ha,hb,List.getElem?_eq_getElem hi]

-- A combined preimage implies preimages for all source tables, only using
-- actual restriction transport, not searching for the offending index.
theorem mux_avoid {A C:Type}(M M':Nat)(hm:0<M)(ts:List (Nat→Bool))
    (fits:ts.length*M≤M')
    (old:A→Nat→Bool)(small:C→Nat→Bool)
    (transport:∀ c:C,∀ i<ts.length,∃ a:A,∀ x<M,old a x=small c (i*M+x))
    (hard:∃ i, ∃ hi:i<ts.length,∀ a:A,∃ x<M,old a x≠ts[i] x):
    ∀ c:C,∃ x<M',small c x≠mux M ts x:=by
  obtain ⟨i,hi,hh⟩:=hard
  intro c;obtain ⟨a,ha⟩:=transport c i hi
  obtain ⟨x,hx,hne⟩:=hh a
  refine ⟨i*M+x,?_,?_⟩
  · have hp:(i+1)*M≤ts.length*M:=Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul,Nat.one_mul] at hp;omega
  · rw [←ha x hx,mux_extract M i x hm hx ts hi];exact hne

/-- Exact scaled width inequality for all sufficiently large new-length r'.
A=k+1+d,C=k'+1,s overhead; r=floor((Cr'-s)/A). If kC>k'A,
the old exponent exceeds new by at least any fixed slack q eventually.
This integer product condition is precisely k>k'(1+d). -/
theorem scaled (k k' A C s r' q:Nat)(hA:0<A)
    (hdelta:k'*A<k*C)(ht:C*r'≥s)
    (hr:(k*C-k'*A)*r'≥k*(s+A)+q*A):
    k'*r'+q≤k*((C*r'-s)/A):=by
  let r:Nat:=(C*r'-s)/A
  have hd:=Nat.mod_add_div (C*r'-s) A
  have hm:=(Nat.mod_lt (C*r'-s) hA)
  have hbound:A*r+A>C*r'-s:=by dsimp [r];omega
  have hpos:k>0:=by cases k <;> simp_all
  have hm2:=Nat.mul_lt_mul_of_pos_left hbound hpos
  have hsub:(k*C-k'*A)*r'+k'*A*r'=k*C*r':=by
    rw [←Nat.add_mul,Nat.sub_add_cancel (by omega : k'*A≤k*C)]
  have hh:=Nat.mul_add k (A*r) A
  -- use nonnegative products and exact subtraction to compare scaled integers
  have hmul:k*(C*r'-s)+k*s=k*C*r':=by
    rw [←Nat.mul_add,Nat.sub_add_cancel ht,Nat.mul_assoc]
  rw [hh] at hm2
  rw [Nat.mul_add] at hr
  have htar:(k'*r'+q)*A=k'*A*r'+q*A:=by rw [Nat.add_mul];ac_rfl
  have htar':k*r*A=k*(A*r):=by ac_rfl
  have hh2:(k'*r'+q)*A≤k*r*A:=by rw [htar,htar'];omega
  exact (Nat.le_of_mul_le_mul_right hh2 hA)

#print axioms address
#print axioms mux_extract
#print axioms mux_avoid
#print axioms scaled
end ATG.G2732.Menu
