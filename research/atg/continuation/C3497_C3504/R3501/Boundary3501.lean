import Prefix3493
namespace ATG.R3501
open ATG.PaperII ATG.R3477 ATG.R3493

-- Compact boundary relation: positive predecessor and absent next
-- prefix. It is the intersection of an existential condition and
-- the complement of another existential condition.
def Boundary (candidate:List Word→Word)(cap j:Nat):Prop:=
 Reach candidate cap j ∧ ¬Reach candidate cap (j+1)

theorem boundary_unique {candidate cap a b}
 (ha:Boundary candidate cap a)(hb:Boundary candidate cap b):a=b:=by
 by_cases h:a=b
 · exact h
 · by_cases hh:a<b
   · exact False.elim (ha.2 (reach_mono (by omega) hb.1))
   · exact False.elim (hb.2 (reach_mono (by omega) ha.1))

theorem boundary_exists (candidate:List Word→Word)(cap q:Nat)
 (h:¬Reach candidate cap q):∃j,j<q∧Boundary candidate cap j:=by
 induction q with
 | zero=>exact False.elim (h (reach_zero candidate cap))
 | succ q ih=>
   by_cases hq:Reach candidate cap q
   · exact ⟨q,by omega,hq,h⟩
   · obtain ⟨j,hj,hr⟩:=ih hq
     exact ⟨j,by omega,hr⟩

-- Additional checker for non-reach need not be EF or native ER.
-- Its sound acceptance is sufficient for the prefix-to-terminal
-- bridge; no general efficient checker is inferred.
def CutSound (candidate:List Word→Word)(cap:Nat)(Cert:Nat→Word→Bool):Prop:=
 ∀j c,Cert j c=true→¬Reach candidate cap j

theorem checked_cut_terminal {candidate cap Cert j ps c}
 (hs:CutSound candidate cap Cert)(hc:Cert (j+1) c=true)
 (hl:List.length ps=j)(hp:prefixOK candidate cap ps=true):
 ∀p,accepted cap (candidate ps.reverse) p=false:=
 max_prefix_blocks hl hp (hs _ _ hc)

theorem checked_cut_excludes_val {candidate cap Cert j ps c w}
 (hs:CutSound candidate cap Cert)(hc:Cert (j+1) c=true)
 (hl:List.length ps=j)(hp:prefixOK candidate cap ps=true)
 (hw:(true::w).length≤cap):
 RawParser.verify (candidate ps.reverse) w=false:=
 max_excludes_actual_val hl hp (hs _ _ hc) hw

theorem checked_cut_excludes_er {candidate cap Cert j ps c proof}
 (hs:CutSound candidate cap Cert)(hc:Cert (j+1) c=true)
 (hl:List.length ps=j)(hp:prefixOK candidate cap ps=true)
 (hw:(false::proof).length≤cap):
 histER (candidate ps.reverse) proof=false:=
 max_excludes_actual_er hl hp (hs _ _ hc) hw

-- Exact finite DP certificate: all actual step targets from a
-- represented reachable state included in the next certified mask.
-- No EF proof is required to certify this special finite no-path.
def maskClosed {S:Type}(edge:Nat→S→S→Prop)(m:Nat→S→Prop)(q:Nat):Prop:=
 ∀i,i<q→∀s t,m i s→edge i s t→m (i+1) t
def Path {S:Type}(edge:Nat→S→S→Prop)(p:Nat→S)(q:Nat):Prop:=
 ∀i,i<q→edge i (p i) (p (i+1))
theorem mask_path {S:Type}(edge:Nat→S→S→Prop)(m:Nat→S→Prop)
 (p:Nat→S)(q:Nat)(h:maskClosed edge m q)(hp:Path edge p q)(h0:m 0 (p 0)):
 ∀i,i≤q→m i (p i):=by
 intro i
 induction i with
 | zero=>intro _;exact h0
 | succ i ih=>intro hi;exact h i (by omega) _ _ (ih (by omega)) (hp i (by omega))
theorem empty_mask_no_path {S:Type}(edge:Nat→S→S→Prop)(m:Nat→S→Prop)
 (q:Nat)(h:maskClosed edge m q)(he:∀s,¬m q s):
 ¬∃p:Nat→S,Path edge p q ∧ m 0 (p 0):=by
 rintro ⟨p,hp,h0⟩
 exact he _ (mask_path edge m p q h hp h0 q (Nat.le_refl q))

#print axioms boundary_unique
#print axioms boundary_exists
#print axioms checked_cut_terminal
#print axioms checked_cut_excludes_val
#print axioms checked_cut_excludes_er
#print axioms mask_path
#print axioms empty_mask_no_path
end ATG.R3501
