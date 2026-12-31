import Signed3477
namespace ATG.R3477
open ATG.PaperII

-- Stage aggregator receives *actual* candidate output words (after
-- finite simulation); no answer sign asserted by its producer matters.
def firstChecked(F:Word):List Word→Option Bool
 | []=>none
 | p::ps=>match signCheck F p with
   | some b=>some b
   | none=>firstChecked F ps

theorem firstChecked_sound {F:Word}{ps:List Word}{b:Bool}(h:firstChecked F ps=some b):
 ∃p∈ps,signCheck F p=some b:=by
 induction ps with
 | nil=>simp [firstChecked] at h
 | cons p rest ih=>
   simp only [firstChecked] at h
   cases he:signCheck F p with
   | none=>
     have hrest:firstChecked F rest=some b:=by simpa [he] using h
     obtain ⟨w,hm,hw⟩:=ih hrest
     exact ⟨w,by simp [hm],hw⟩
   | some c=>
     simp [he] at h
     subst c
     exact ⟨p,by simp,he⟩

theorem firstChecked_complete {F p:Word}{ps:List Word}{b:Bool}
 (hp:p∈ps)(h:signCheck F p=some b):firstChecked F ps=some b:=by
 induction ps with
 | nil=>simp at hp
 | cons q rest ih=>
   simp only [firstChecked]
   cases he:signCheck F q with
   | none=>
     rcases List.mem_cons.mp hp with heq|hm
     · subst q;rw [h] at he;contradiction
     · exact ih hm
   | some c=>
     rw [sign_unique he h]

theorem checked_stages_consistent {F:Word}{ps qs:List Word}{b c:Bool}
 (hp:firstChecked F ps=some b)(hq:firstChecked F qs=some c):b=c:=by
 obtain ⟨p,_,h⟩:=firstChecked_sound hp
 obtain ⟨q,_,k⟩:=firstChecked_sound hq
 exact sign_unique h k

-- Explicit exponent recurrence for the finite Herbrand budget.
def powerStep (C:Nat):Nat→Nat
 | 0=>1
 | m+1=>1+C*(powerStep C m+1)

theorem powerStep_pos(C m:Nat):1≤powerStep C m:=by
 cases m <;> simp [powerStep]

theorem budget_step (b C X e:Nat)(hb:2≤b)(hc:C≤b)(he:1≤e)(hx:X≤b^e):
 C*(X+b)^C≤b^(1+C*(e+1)):=by
 have hp:b≤b^e:=by
   calc b=b^1:=by simp
        _≤b^e:=Nat.pow_le_pow_right (by omega : 0<b) he
 have hsum:X+b≤b^(e+1):=by
   rw [Nat.pow_succ]
   calc X+b≤b^e+b^e:=Nat.add_le_add hx hp
        _=b^e*2:=by omega
        _≤b^e*b:=Nat.mul_le_mul_left _ hb
 have hpow:(X+b)^C≤(b^(e+1))^C:=Nat.pow_le_pow_left hsum _
 calc C*(X+b)^C≤b*(b^(e+1))^C:=Nat.mul_le_mul hc hpow
      _=b^(1+C*(e+1)):=by rw [←Nat.pow_mul,←Nat.pow_succ']; congr 1 <;> simp [Nat.mul_comm, Nat.add_comm]

theorem budget_domination (b C:Nat)(A:Nat→Nat)(hb:2≤b)(hc:C≤b)
 (h0:A 0≤b)(hs:∀m,A (m+1)≤C*(A m+b)^C):
 ∀m,A m≤b^(powerStep C m):=by
 intro m
 induction m with
 | zero=>simpa [powerStep] using h0
 | succ m ih=>
   exact Nat.le_trans (hs m) (budget_step b C (A m) (powerStep C m) hb hc (powerStep_pos C m) ih)

#print axioms firstChecked_sound
#print axioms firstChecked_complete
#print axioms checked_stages_consistent
#print axioms budget_step
#print axioms budget_domination
end ATG.R3477
