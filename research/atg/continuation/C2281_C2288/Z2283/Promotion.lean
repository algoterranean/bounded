import Std
namespace Z2283
-- The unchanged prefix contribution is p; an earlier zero becomes one.
-- The entire reset suffix has value less than its radix weight.
theorem lex_promotion (p weight oldTail newTail:Nat)
 (oldBound:oldTail<weight) :
 p+oldTail < p+weight+newTail := by omega
theorem finite_rank_bound (r k:Nat) (h:r<k) : r+1≤k := by omega
theorem same_owner_sound {F W I:Type}(key:I→F)(owner:I→I)
 (Val:F→W→Prop)(h:∀i,key (owner i)=key i) (i:I)(w:W)
 (hit:Val (key i) w):Val (key (owner i)) w := by
 rw[h];exact hit
theorem final_no_challenge {F W:Type}(Val:F→W→Prop)
 (keys:List F)(candidates:List W)(negative:F→Prop)
 (nohit:¬∃f∈keys,negative f ∧ ∃w∈candidates,Val f w)
 (f:F)(w:W)(hf:f∈keys)(hn:negative f)(hw:w∈candidates):¬Val f w :=
 fun h=>nohit ⟨f,hf,hn,w,hw,h⟩
theorem promoted_retained {F W:Type}(Val:F→W→Prop)(f g:F)(w:W)
 (same:f=g)(h:Val f w):Val g w := by rw[←same];exact h
theorem causal_prefix {A S F:Type}(query:A→List S→F)
 (a:A)(pre newPre:List S)(h:pre=newPre):query a pre=query a newPre := by rw[h]
#print axioms lex_promotion
#print axioms finite_rank_bound
#print axioms same_owner_sound
#print axioms final_no_challenge
#print axioms promoted_retained
#print axioms causal_prefix
end Z2283
