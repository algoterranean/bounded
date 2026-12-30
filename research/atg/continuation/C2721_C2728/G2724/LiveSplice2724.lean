import Std
namespace ATG.G2724.Splice

def nand (a b:Bool):Bool:= !(a&&b)

/-- The final four gates force a true mask using the preceding live chain,
then return the original circuit output by a pair of NAND operations. -/
def mask (p y:Bool):Bool := let a:=nand p p; let b:=nand p a; let d:=nand y b; nand d d

theorem mask_exact (p y:Bool):mask p y=y:=by cases p <;> cases y <;> decide

def chainRow (N i:Nat)(h:Bool):Nat×Nat := (if i=0 then 0 else N+i-1,h.toNat)

theorem chain_legal (N i:Nat)(h:Bool)(hN:2≤N):
    (chainRow N i h).1 < N+i ∧ (chainRow N i h).2 < N+i:=by
  unfold chainRow;cases h <;> simp <;> split <;> omega

theorem chain_parent (N i:Nat)(h:Bool):(chainRow N (i+1) h).1=N+i:=by simp [chainRow]

/-- Insert live chain of L rows before the compact circuit: primary indices
unchanged; internal output indices uniformly offset. -/
def remap (N L p:Nat):Nat:=if p<N then p else p+L

theorem remap_input (N L p:Nat)(hp:p<N):remap N L p=p:=by simp [remap,hp]
theorem remap_live (N L i:Nat):remap N L (N+i)=N+L+i:=by unfold remap;split <;> omega

theorem remap_legal (N L i p:Nat)(hp:p<N+i):remap N L p<N+L+i:=by
  unfold remap;split <;> omega

def tailRows (p y b:Nat):List (Nat×Nat):=[(p,p),(p,b),(y,b+1),(b+2,b+2)]
-- b is actual first final gate's wire index; p=chain output, y=old output.
theorem tail_legal (p y b:Nat)(hp:p<b)(hy:y<b):
    (∀ i (h:i<(tailRows p y b).length), ((tailRows p y b)[i]).1<b+i ∧ ((tailRows p y b)[i]).2<b+i):=by
  intro i hi
  simp [tailRows] at hi
  have h:i=0∨i=1∨i=2∨i=3:=by omega
  rcases h with rfl|rfl|rfl|rfl <;> simp [tailRows] <;> omega

/-- Every member of tail receives a path to final output, and chain output
and original output are both used (even though chain semantics cancels). -/
theorem tail_live (p y b:Nat): (tailRows p y b)[0]!.1=p ∧ (tailRows p y b)[1]!.2=b ∧
    (tailRows p y b)[2]!.1=y ∧ (tailRows p y b)[2]!.2=b+1 ∧ (tailRows p y b)[3]!.1=b+2 := by simp [tailRows]

#print axioms mask_exact
#print axioms chain_legal
#print axioms chain_parent
#print axioms remap_input
#print axioms remap_live
#print axioms remap_legal
#print axioms tail_legal
#print axioms tail_live
end ATG.G2724.Splice
