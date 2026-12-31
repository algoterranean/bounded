import Std
namespace ATG.Quotient3267

variable {S Q R W V:Type}
variable (query:S→Q)(rep:Nat→R)(cls:S→Nat)
variable (actual:Q→W→Prop)(canonical:R→V→Prop)
variable (up:S→W→V)(down:S→V→W)

-- Exact bidirectional witness maps, not mere standard membership.
theorem class_truth
    (hu:∀ s w,actual (query s) w→canonical (rep (cls s)) (up s w))
    (hd:∀ s v,canonical (rep (cls s)) v→actual (query s) (down s v))
    (s:S) :
    (∃ w,actual (query s) w) ↔ ∃ v,canonical (rep (cls s)) v := by
  constructor
  · rintro ⟨w,hw⟩;exact ⟨up s w,hu s w hw⟩
  · rintro ⟨v,hv⟩;exact ⟨down s v,hd s v hv⟩

def ClassExact (m:Nat)(row:Nat→Bool)(wit:Nat→V) : Prop :=
  ∀ j,j<m→
  if row j then canonical (rep j) (wit j) else ∀ v,¬canonical (rep j) v

theorem replay_row
    (hu:∀ s w,actual (query s) w→canonical (rep (cls s)) (up s w))
    (hd:∀ s v,canonical (rep (cls s)) v→actual (query s) (down s v))
    (m:Nat)(row:Nat→Bool)(wit:Nat→V)
    (hm:ClassExact rep canonical m row wit)
    (s:S)(hi:cls s<m) :
    if row (cls s) then actual (query s) (down s (wit (cls s)))
    else ∀ w,¬actual (query s) w := by
  have hx:=hm (cls s) hi
  cases h:row (cls s) with
  | false =>
    simp only [h, Bool.false_eq_true, if_false] at hx ⊢
    intro w hw
    exact hx _ (hu s w hw)
  | true =>
    simp only [h, if_true] at hx ⊢
    exact hd s _ hx

-- Execute arbitrary adaptivity against the precomputed class mask.
def replay (step:S→Bool→S)(cls:S→Nat)(row:Nat→Bool) : Nat→S→List S
  | 0,_ => []
  | k+1,s => s::replay step cls row k (step s (row (cls s)))

theorem replay_truth
    (hu:∀ s w,actual (query s) w→canonical (rep (cls s)) (up s w))
    (hd:∀ s v,canonical (rep (cls s)) v→actual (query s) (down s v))
    (m:Nat)(row:Nat→Bool)(wit:Nat→V)
    (hm:ClassExact rep canonical m row wit)
    (hi:∀ s,cls s<m)(step:S→Bool→S)(k:Nat)(s:S) :
    ∀ z,z∈replay step cls row k s→
    if row (cls z) then actual (query z) (down z (wit (cls z)))
    else ∀ w,¬actual (query z) w := by
  intro z hz
  exact replay_row query rep cls actual canonical up down hu hd m row wit hm z (hi z)

-- Even an advice-only truth vector suffices to decide every input
-- whose bounded class list has exact standard truth.
theorem advice_decision (m:Nat)(row:Nat→Bool)(wit:Nat→V)
    (hm:ClassExact rep canonical m row wit)
    (hu:∀ s w,actual (query s) w→canonical (rep (cls s)) (up s w))
    (hd:∀ s v,canonical (rep (cls s)) v→actual (query s) (down s v))
    (s:S)(hi:cls s<m) :
    row (cls s)=true ↔ ∃ w,actual (query s) w := by
  have h:=replay_row query rep cls actual canonical up down hu hd m row wit hm s hi
  cases e:row (cls s) with
  | false =>
    simp only [e,Bool.false_eq_true,if_false] at h ⊢
    exact ⟨fun f=>by contradiction,fun ⟨w,hw⟩=>h w hw⟩
  | true =>
    simp only [e,if_true] at h ⊢
    exact ⟨fun _=>⟨_,h⟩,fun _=>True.intro⟩

#print axioms class_truth
#print axioms replay_row
#print axioms replay_truth
#print axioms advice_decision
end ATG.Quotient3267
