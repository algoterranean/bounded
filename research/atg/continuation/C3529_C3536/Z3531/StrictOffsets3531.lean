import RowExpansion3523
namespace ATG.PAResearch.Z3531
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3523
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval teval beta)
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "push" => Arithmetic.push

include P in
theorem offsetStepStrict3531(R da dc q a b i:A.α)
 (ho:Offsets3523 A P da dc q R a b)(hi:ltP A i R):
 ltP A (beta E a b i) (beta E a b (A.succ i)):=by
 rw [ho.2 i hi]
 have hp:ltP A A.zero (rowLen3523 A P q (beta E da dc i)):=by
   unfold rowLen3523
   exact lt_le_trans A C _ _ _ (by rw [numSucc2973 A P 15];exact succ_pos A C _) (add_ge_left A _ _)
 have h:=add_lt_mono_left A C _ _ (beta E a b i) hp
 rw [(C).add0] at h;exact h

-- Literal strictness of represented variable offsets. Free [k,R,a,b].
-- Under i, u, v the slots are [v,u,i,k,R,a,b].
def offStrictD3531:DFormula:=
 .imp (dle (.var 0) (.var 1))
   (dallBelow (.var 0) (.ex (.ex
      (dand (dbeta (.var 5) (.var 6) (.var 2) (.var 1))
      (dand (dbeta (.var 5) (.var 6) (.var 3) (.var 0)) (dlt (.var 1) (.var 0)))))))
def offStrictEnv3531(R a b:A.α):A.Env:=fun j=>match j with |0=>R|1=>a|_=>b

include P in
theorem offStrictExact3531(R a b k:A.α):
 feval E (push k (offStrictEnv3531 A R a b)) offStrictD3531↔
 (leP A k R→∀i,ltP A i k→ltP A (beta E a b i) (beta E a b k)):=by
 unfold offStrictD3531
 change (feval E _ (dle _ _)→feval E _ (dallBelow _ _))↔_
 rw [Arithmetic.dle_eval E H,Arithmetic.dallBelow_eval E H]
 apply imp_congr_right;intro _
 apply forall_congr';intro i
 apply imp_congr_right;intro _
 change (∃u v,feval E (push v (push u (push i (push k (offStrictEnv3531 A R a b))))) (dand _ _))↔_
 simp only [Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dlt_eval E H,Arithmetic.teval,Arithmetic.push,offStrictEnv3531]
 constructor
 · rintro ⟨u,v,rfl,rfl,h⟩;exact h
 · intro h;exact ⟨_,_,rfl,rfl,h⟩

include P in
theorem offsetsStrict3531(R da dc q a b:A.α)(ho:Offsets3523 A P da dc q R a b):
 ∀i k,ltP A i k→leP A k R→ltP A (beta E a b i) (beta E a b k):=by
 let ρ:=offStrictEnv3531 A R a b
 have hb:feval E (push A.zero ρ) offStrictD3531:=
   (offStrictExact3531 A P _ _ _ _).mpr (fun _ i hi=>False.elim (not_lt_zero A C _ hi))
 have hs(k:A.α)(h:feval E (push k ρ) offStrictD3531):feval E (push (A.succ k) ρ) offStrictD3531:=by
   apply (offStrictExact3531 A P _ _ _ _).mpr
   intro hk i hi
   have hlt:ltP A k R:=(succ_le_lt A C _ _).mp hk
   have hn:=offsetStepStrict3531 A P R da dc q a b k ho hlt
   rcases ((H).ltSucc _ _).mp hi with hprev|rfl
   · exact lt_trans A C _ _ _ ((offStrictExact3531 A P _ _ _ _).mp h (lt_le A _ _ hlt) i hprev) hn
   · exact hn
 intro i k hi hk
 exact (offStrictExact3531 A P _ _ _ _).mp (expanded_induction A C offStrictD3531 ρ hb hs k) hk i hi

include P in
theorem offsetsMono3531(R da dc q a b:A.α)(ho:Offsets3523 A P da dc q R a b)
 (i k:A.α)(hi:leP A i k)(hk:leP A k R):
 leP A (beta E a b i) (beta E a b k):=by
 rcases (le_lt_or_eq A C _ _).mp hi with h|rfl
 · exact lt_le A _ _ (offsetsStrict3531 A P R da dc q a b ho i k h hk)
 · exact le_refl A C _

def OffInterval3531(a b x i:A.α):Prop:=
 leP A (beta E a b i) x ∧ ltP A x (beta E a b (A.succ i))

-- Coverage is genuine literal PA induction, not an external enumeration.
-- [k,R,a,b], all x, all v -> [v,x,k,R,a,b], ∃r,u,w ->
-- [w,u,r,v,x,k,R,a,b].
def offCoverD3531:DFormula:=
 .imp (dle (.var 0) (.var 1)) (.all (.all
  (.imp (dand (dbeta (.var 4) (.var 5) (.var 2) (.var 0)) (dlt (.var 1) (.var 0)))
   (.ex (.ex (.ex
    (dand (dlt (.var 2) (.var 5))
     (dand (dbeta (.var 7) (.var 8) (.var 2) (.var 1))
      (dand (dbeta (.var 7) (.var 8) (.succ (.var 2)) (.var 0))
       (dand (dle (.var 1) (.var 4)) (dlt (.var 4) (.var 0))))))))))))

include P in
theorem offCoverExact3531(R a b k:A.α):
 feval E (push k (offStrictEnv3531 A R a b)) offCoverD3531↔
 (leP A k R→∀x,ltP A x (beta E a b k)→∃i,ltP A i k∧OffInterval3531 A P a b x i):=by
 unfold offCoverD3531 OffInterval3531
 change (feval E _ (dle _ _)→∀x v,feval E (push v (push x (push k (offStrictEnv3531 A R a b)))) (dand _ _)→∃i u w,feval E _ (dand _ _))↔_
 simp only [Arithmetic.dle_eval E H,Arithmetic.dand_eval,Arithmetic.dbeta_eval E H,Arithmetic.dlt_eval E H,Arithmetic.teval,Arithmetic.push,offStrictEnv3531]
 constructor
 · intro h hk x hx
   obtain ⟨i,u,w,hi,rfl,rfl,hlo,hhi⟩:=h hk x _ ⟨rfl,hx⟩
   exact ⟨i,hi,hlo,hhi⟩
 · intro h hk x v ⟨he,hv⟩
   change v=beta E a b k at he
   subst v
   obtain ⟨i,hi,hlo,hhi⟩:=h hk x hv
   exact ⟨i,_,_,hi,rfl,rfl,hlo,hhi⟩

include P in
theorem offsetsCover3531(R da dc q a b:A.α)(ho:Offsets3523 A P da dc q R a b):
 ∀x,ltP A x (beta E a b R)→∃i,ltP A i R∧OffInterval3531 A P a b x i:=by
 let ρ:=offStrictEnv3531 A R a b
 have hb:feval E (push A.zero ρ) offCoverD3531:=by
   apply (offCoverExact3531 A P _ _ _ _).mpr
   intro _ x hx;rw [ho.1] at hx
   exact False.elim (not_lt_zero A C _ hx)
 have hs(k:A.α)(h:feval E (push k ρ) offCoverD3531):feval E (push (A.succ k) ρ) offCoverD3531:=by
   apply (offCoverExact3531 A P _ _ _ _).mpr
   intro hk x hx
   have hlt:ltP A k R:=(succ_le_lt A C _ _).mp hk
   by_cases hprev:ltP A x (beta E a b k)
   · obtain ⟨i,hi,hint⟩:=(offCoverExact3531 A P _ _ _ _).mp h (lt_le A _ _ hlt) x hprev
     exact ⟨i,lt_trans A C _ _ _ hi (lt_self_succ A C _),hint⟩
   · exact ⟨k,lt_self_succ A C _,not_lt_le A C _ _ hprev,hx⟩
 exact (offCoverExact3531 A P _ _ _ _).mp (expanded_induction A C offCoverD3531 ρ hb hs R) (le_refl A C _)

include P in
theorem offsetsUniqueInterval3531(R da dc q a b x i k:A.α)
 (ho:Offsets3523 A P da dc q R a b)(hi:ltP A i R)(hk:ltP A k R)
 (hI:OffInterval3531 A P a b x i)(hK:OffInterval3531 A P a b x k):i=k:=by
 rcases le_total A C i k with h|h
 · rcases (le_lt_or_eq A C _ _).mp h with hlt|he
   · have hm:=offsetsMono3531 A P R da dc q a b ho (A.succ i) k ((succ_le_lt A C _ _).mpr hlt) (lt_le A _ _ hk)
     exact False.elim (lt_not_le A C _ _ hI.2 (le_trans A C _ _ _ hm hK.1))
   · exact he
 · rcases (le_lt_or_eq A C _ _).mp h with hlt|he
   · have hm:=offsetsMono3531 A P R da dc q a b ho (A.succ k) i ((succ_le_lt A C _ _).mpr hlt) (lt_le A _ _ hi)
     exact False.elim (lt_not_le A C _ _ hK.2 (le_trans A C _ _ _ hm hI.1))
   · exact he.symm

#print axioms offsetStepStrict3531
#print axioms offStrictExact3531
#print axioms offsetsStrict3531
#print axioms offsetsMono3531
#print axioms offCoverExact3531
#print axioms offsetsCover3531
#print axioms offsetsUniqueInterval3531
end ATG.PAResearch.Z3531
