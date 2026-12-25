import LiteralFOLTranslate

namespace ATG.LiteralFOL
open ATG.TwoSorted ATG.TwoSorted.FullFormula FirstOrder FirstOrder.Language
open FirstOrder.Language.Structure
open scoped FirstOrder
noncomputable section

variable {M : Model.{0,0}} {V : Type} [lang.Structure V] (I : SortedInterp M V)

def MapOK {α A : Type} {n : Nat} (f : A→V) (u : Nat→A)
    (N : Maps α n) (v : α→V) (xs : Fin n→V) (k : Nat) : Prop :=
  ∀ j,j<k→(N j).realize (Sum.elim v xs)=f (u j)

theorem liftTerm_realize {α : Type} {n : Nat} (t : MT α n) (v : α→V) (xs : Fin n→V) (a : V) :
    (liftTerm t).realize (Sum.elim v (Fin.snoc xs a))=t.realize (Sum.elim v xs) := by
  rw [liftTerm,Term.realize_relabel]
  congr 1
  funext j
  cases j <;> simp [Sum.map,Function.comp_def,id]

theorem lastTerm_realize {α : Type} {n : Nat} (v : α→V) (xs : Fin n→V) (a : V) :
    (lastTerm : MT α (n+1)).realize (Sum.elim v (Fin.snoc xs a))=a := by
  simp [lastTerm]

theorem MapOK.lift {α A : Type} {n k : Nat} {f : A→V} {u : Nat→A}
    {N : Maps α n} {v : α→V} {xs : Fin n→V}
    (h : MapOK f u N v xs k) (a : V) :
    MapOK f u (liftMap N) v (Fin.snoc xs a) k := by
  intro j hj
  exact (liftTerm_realize (N j) v xs a).trans (h j hj)

theorem MapOK.push {α A : Type} {n k : Nat} {f : A→V} {u : Nat→A}
    {N : Maps α n} {v : α→V} {xs : Fin n→V}
    (h : MapOK f u N v xs k) (a : A) :
    MapOK f (push a u) (pushMap N) v (Fin.snoc xs (f a)) (k+1) := by
  intro j hj
  cases j with
  | zero=>exact lastTerm_realize v xs (f a)
  | succ j=>exact (liftTerm_realize (N j) v xs (f a)).trans (h j (by omega))

theorem term_vec_one {α : Type} {n : Nat} (t : MT α n) (v : α⊕Fin n→V) :
    (fun i : Fin 1=>((![t] : Fin 1→MT α n) i).realize v)=![t.realize v] := by
  funext i
  fin_cases i
  rfl

theorem term_vec_two {α : Type} {n : Nat} (t u : MT α n) (v : α⊕Fin n→V) :
    (fun i : Fin 2=>((![t,u] : Fin 2→MT α n) i).realize v)=![t.realize v,u.realize v] := by
  funext i
  fin_cases i <;> rfl

theorem termTrans_realize {α : Type} {n kn ks : Nat} (t : NTerm)
    (N S : Maps α n) (v : α→V) (xs : Fin n→V) (ne : NEnv M) (se : SEnv M)
    (hN : MapOK I.num ne N v xs kn) (hS : MapOK I.str se S v xs ks)
    (ht : termScoped kn ks t) :
    (termTrans N S t).realize (Sum.elim v xs)=I.num (evalTerm M ne se t) := by
  induction t with
  | var j=>exact hN j ht
  | zero =>
    simp only [termTrans,constTerm,Term.realize_func,evalTerm]
    have h : (fun i : Fin 0 => ((Fin.elim0 i : MT α n).realize (Sum.elim v xs)))=Fin.elim0 := by
      funext i; exact Fin.elim0 i
    rw [h]; exact I.zero_val
  | one =>
    simp only [termTrans,constTerm,Term.realize_func,evalTerm]
    have h : (fun i : Fin 0 => ((Fin.elim0 i : MT α n).realize (Sum.elim v xs)))=Fin.elim0 := by
      funext i; exact Fin.elim0 i
    rw [h]; exact I.one_val
  | add a b iha ihb =>
    simp only [termTrans,addTerm,Term.realize_func,term_vec_two,evalTerm]
    rw [iha ht.1,ihb ht.2]
    exact I.add_val _ _
  | mul a b iha ihb =>
    simp only [termTrans,mulTerm,Term.realize_func,term_vec_two,evalTerm]
    rw [iha ht.1,ihb ht.2]
    exact I.mul_val _ _
  | length j =>
    simp only [termTrans,lenTerm,Term.realize_func,term_vec_one,evalTerm]
    rw [hS j ht]
    exact I.len_val _

theorem relOne_realize {α : Type} {n : Nat} (r : Rel 1) (t : MT α n)
    (v : α→V) (xs : Fin n→V) :
    (relOne r t).Realize v xs ↔ RelMap (L:=lang) r ![t.realize (Sum.elim v xs)] :=
  BoundedFormula.realize_rel₁

theorem relTwo_realize {α : Type} {n : Nat} (r : Rel 2) (t u : MT α n)
    (v : α→V) (xs : Fin n→V) :
    (relTwo r t u).Realize v xs ↔ RelMap (L:=lang) r ![t.realize (Sum.elim v xs),u.realize (Sum.elim v xs)] :=
  BoundedFormula.realize_rel₂

theorem numTag_realize {α : Type} {n : Nat} (v : α→V) (xs : Fin n→V) (a : V) :
    (relOne Rel.num lastTerm).Realize v (Fin.snoc xs a) ↔ ∃ b,I.num b=a := by
  rw [relOne_realize,lastTerm_realize,I.num_range]
theorem strTag_realize {α : Type} {n : Nat} (v : α→V) (xs : Fin n→V) (a : V) :
    (relOne Rel.str lastTerm).Realize v (Fin.snoc xs a) ↔ ∃ b,I.str b=a := by
  rw [relOne_realize,lastTerm_realize,I.str_range]

#print axioms liftTerm_realize
#print axioms MapOK.lift
#print axioms MapOK.push
#print axioms termTrans_realize
#print axioms numTag_realize
#print axioms strTag_realize
end
end ATG.LiteralFOL
