import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import PLSCompose2811

namespace Z2811

-- ITER with ordered finite state labels. The usual circuit ITER problem
-- uses all n-bit words; this is the exact finite totality/local-step core.
def IterGoal {N:Nat}(f:Fin (N+1)→Fin (N+1))(i:Fin (N+1)):Prop:=
  (i=0∧(f 0).val≤0) ∨ (i.val<(f i).val∧(f (f i)).val≤(f i).val)

def iterTask (N:Nat)(f:Fin (N+1)→Fin (N+1)):
    LocalTask Unit (Fin (N+1)) (Fin (N+1)) where
  feasible _ i:=i=0 ∨ i.val<(f i).val
  initial _:=0
  next _ i:=if i.val<(f i).val∧(f i).val<(f (f i)).val then f i else i
  cost _ i:=N-i.val
  result _ i:=i
  init_ok _:=Or.inl rfl
  next_ok _ i h:=by
    split
    · exact Or.inr (‹_∧_›.2)
    · exact h
  descent _ i h:=by
    split
    · right;have hi:=i.isLt;have hf:=(f i).isLt;have hh:=‹_∧_›.1;omega
    · exact Or.inl rfl

theorem iter_local_solves (N:Nat)(f:Fin (N+1)→Fin (N+1))(i:Fin (N+1))
    (hF:(iterTask N f).feasible () i)(hN:(iterTask N f).next () i=i):IterGoal f i:=by
  change (if i.val<(f i).val∧(f i).val<(f (f i)).val then f i else i)=i at hN
  have hn:¬(i.val<(f i).val∧(f i).val<(f (f i)).val):=by
    intro h
    rw [if_pos h] at hN
    exact Nat.lt_irrefl i.val (by simpa only [hN] using h.1)
  by_cases hi:i.val<(f i).val
  · exact Or.inr ⟨hi,Nat.le_of_not_gt (fun h=>hn ⟨hi,h⟩)⟩
  · rcases hF with he|hh
    · subst i;exact Or.inl ⟨rfl,Nat.le_of_not_gt hi⟩
    · exact False.elim (hi hh)

theorem iter_total (N:Nat)(f:Fin (N+1)→Fin (N+1)):∃i,IterGoal f i:=by
  classical
  let T:=iterTask N f
  have hex:∃j:Nat,∃i,T.feasible () i∧T.cost () i=j:=⟨T.cost () (T.initial ()),T.initial (),T.init_ok (),rfl⟩
  let k:=Nat.find hex
  obtain ⟨i,hi,he⟩:=Nat.find_spec hex
  refine ⟨i,iter_local_solves N f i hi ?_⟩
  rcases T.descent () i hi with h|h
  · exact h
  · have hb:∃t,T.feasible () t∧T.cost () t=T.cost () (T.next () i):=
      ⟨T.next () i,T.next_ok () i hi,rfl⟩
    have hk:=Nat.find_min' hex hb
    rw [he] at h
    exact False.elim (Nat.not_lt_of_ge hk h)

-- EOL active in/out edge checks. Self-loops are ignored.
variable {V:Type} [Fintype V] [DecidableEq V]
variable (S P:V→V)

def HasOut (x:V):Prop:=S x≠x∧P (S x)=x
def HasIn (x:V):Prop:=P x≠x∧S (P x)=x
def EOLGoal (origin x:V):Prop:=
  (x=origin∧¬(HasOut S P origin∧¬HasIn S P origin))∨
  (x≠origin∧((HasOut S P x∧¬HasIn S P x)∨(HasIn S P x∧¬HasOut S P x)))

def out_in_equiv : {v:V//HasOut S P v}≃{v:V//HasIn S P v} where
  toFun a:=⟨S a.1,by
    refine ⟨?_,?_⟩
    · rw [a.2.2];exact Ne.symm a.2.1
    · rw [a.2.2]⟩
  invFun b:=⟨P b.1,by
    refine ⟨?_,?_⟩
    · rw [b.2.2];exact Ne.symm b.2.1
    · rw [b.2.2]⟩
  left_inv a:=Subtype.ext a.2.2
  right_inv b:=Subtype.ext b.2.2

instance (x:V):Decidable (HasOut S P x):=by unfold HasOut;infer_instance
instance (x:V):Decidable (HasIn S P x):=by unfold HasIn;infer_instance
theorem eol_card : Fintype.card {v:V//HasOut S P v}=Fintype.card {v:V//HasIn S P v}:=by
  classical
  exact Fintype.card_congr (out_in_equiv S P)

theorem eol_total (origin:V):∃v,EOLGoal S P origin v:=by
  classical
  by_cases hs:HasOut S P origin∧¬HasIn S P origin
  · by_contra hnone
    have hInOut (x:V)(hx:HasIn S P x):HasOut S P x:=by
      by_cases he:x=origin
      · exact False.elim (hs.2 (he ▸ hx))
      · by_contra ho
        exact hnone ⟨x,Or.inr ⟨he,Or.inr ⟨hx,ho⟩⟩⟩
    let embed:{v:V//HasIn S P v}→{v:V//HasOut S P v}:=
      fun x=>⟨x.1,hInOut _ x.2⟩
    have hinj:Function.Injective embed:=fun x y h=>Subtype.ext (congrArg (fun z:{v:V//HasOut S P v}=>z.val) h)
    have hns:¬ Function.Surjective embed:=by
      rintro hsurj
      obtain ⟨v,hv⟩:=hsurj ⟨origin,hs.1⟩
      have he:v.val=origin:=congrArg (fun z:{v:V//HasOut S P v}=>z.val) hv
      exact hs.2 (he ▸ v.2)
    have hlt:=Fintype.card_lt_of_injective_not_surjective embed hinj hns
    have hc:=eol_card S P
    omega
  · exact ⟨origin,Or.inl ⟨rfl,hs⟩⟩

-- Efficiently clamp arbitrary input circuits so the usual monotonic
-- promise is automatic; invalid distinguished origin is local dummy.
def clampIter {N:Nat}(f:Fin (N+1)→Fin (N+1))(i:Fin (N+1)):Fin (N+1):=
  if i.val≤(f i).val then f i else i

theorem clamp_monotone {N:Nat}(f:Fin (N+1)→Fin (N+1))(i:Fin (N+1)):
    i.val≤(clampIter f i).val:=by
  unfold clampIter;split
  · assumption
  · exact Nat.le_refl _

theorem clamp_preserves {N:Nat}(f:Fin (N+1)→Fin (N+1))
    (h:∀ i,i.val≤(f i).val):clampIter f=f:=by
  funext i;simp [clampIter,h i]

theorem iter_standard_goal {N:Nat}(f:Fin (N+1)→Fin (N+1))
    (h:∀ i,i.val≤(f i).val)(h0:0<(f 0).val):
    ∃i,i.val<(f i).val∧f (f i)=f i:=by
  obtain ⟨i,hi⟩:=iter_total N f
  rcases hi with hg|hg
  · exact False.elim (Nat.not_lt_of_ge hg.2 h0)
  · exact ⟨i,hg.1,Fin.ext (Nat.le_antisymm hg.2 (h (f i)))⟩

#print axioms clamp_monotone
#print axioms clamp_preserves
#print axioms iter_standard_goal
#print axioms iter_local_solves
#print axioms iter_total
#print axioms out_in_equiv
#print axioms eol_card
#print axioms eol_total
end Z2811
