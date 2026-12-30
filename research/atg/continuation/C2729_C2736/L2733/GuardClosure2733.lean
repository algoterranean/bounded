import TermGuard2733
namespace ATG.PAResearch.L2733
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

theorem term_local_transport {k a b k' r s y:A.α}(map:A.α→A.α)
    (hi:∀i,ltP A i k→ltP A (map i) k')
    (hv:∀i,ltP A i k→betaM A P r s (map i)=betaM A P a b i)
    (h:TermLocal A P k a b y):TermLocal A P k' r s y:=by
  rcases h with h|⟨i,hil,he⟩|⟨i,j,hil,hjl,he⟩|⟨i,j,hil,hjl,he⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨map i,hi i hil,by rw [hv i hil];exact he⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨map i,map j,hi i hil,hi j hjl,by rw [hv i hil,hv j hjl];exact he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨map i,map j,hi i hil,hi j hjl,by rw [hv i hil,hv j hjl];exact he⟩))

theorem term_copy_trace (n a b q d e r s:A.α)
    (hf:TermTrace A P n a b)(hg:TermTrace A P q d e)
    (hcopy:copyRel A P n a b d e (A.succ q) r s):
    TermTrace A P (A.add n (A.succ q)) r s:=by
  intro k hk
  rcases shifted_index_decompose A P hk with h|⟨j,hj,rfl⟩
  · rw [hcopy.1 k h]
    exact term_local_transport A P id (fun _ hi=>hi)
      (fun i hi=>hcopy.1 i (le_trans A C _ _ _ (lt_le A _ _ hi) h)) (hf k h)
  · rw [hcopy.2 j hj]
    exact term_local_transport A P (shift A n)
      (fun i hi=>add_lt_mono_left A C _ _ _ hi)
      (fun i hi=>hcopy.2 i (lt_trans A C _ _ _ hi hj))
      (hg j ((lt_succ_le A C _ _).mp hj))

theorem term_append {n a b y:A.α}(h:TermTrace A P n a b)(hnew:TermLocal A P (A.succ n) a b y):
    ∃r s,TermTrace A P (A.succ n) r s∧betaM A P r s (A.succ n)=y:=by
  obtain ⟨r,s,hp,hn⟩:=(expanded_beta A C).append a b n y
  refine ⟨r,s,?_,hn⟩
  intro k hk
  rcases (le_succ_cases A C _ _).mp hk with hle|rfl
  · rw [show betaM A P r s k=betaM A P a b k from hp k hle]
    exact term_local_transport A P id (fun _ hi=>hi)
      (fun i hi=>hp i (le_trans A C _ _ _ (lt_le A _ _ hi) hle)) (h k hle)
  · rw [show betaM A P r s (A.succ n)=y from hn]
    exact term_local_transport A P id (fun _ hi=>hi) (fun i hi=>hp i ((lt_succ_le A C _ _).mp hi)) hnew

theorem guard_zero:TermGuard A P (zeroCodeM A):=by
  obtain ⟨a,b,h⟩:=(expanded_beta A C).singleton (zeroCodeM A)
  have he:betaM A P a b A.zero=zeroCodeM A:=h
  refine ⟨A.zero,a,b,?_,he⟩
  intro k hk
  have hk':k=A.zero:=le_antisymm A C _ _ hk (zero_le A C _)
  subst k
  exact Or.inl he

theorem guard_succ {u:A.α}(hu:TermGuard A P u):TermGuard A P (succCodeM A u):=by
  obtain ⟨n,a,b,h,he⟩:=hu
  have hnew:TermLocal A P (A.succ n) a b (succCodeM A u):=
    Or.inr (Or.inl ⟨n,lt_self_succ A C n,by rw [he]⟩)
  obtain ⟨r,s,ht,he⟩:=term_append A P h hnew
  exact ⟨A.succ n,r,s,ht,he⟩

theorem guard_binary (op:A.α→A.α→A.α)
    (hop:op=addCodeM A∨op=mulCodeM A){u v:A.α}(hu:TermGuard A P u)(hv:TermGuard A P v):
    TermGuard A P (op u v):=by
  obtain ⟨n,a,b,h1,he1⟩:=hu
  obtain ⟨q,d,e,h2,he2⟩:=hv
  obtain ⟨r,s,hcopy⟩:=copy_rel_exists A P n a b d e (A.succ q)
  let m:=A.add n (A.succ q)
  have ht:TermTrace A P m r s:=term_copy_trace A P n a b q d e r s h1 h2 hcopy
  have hm:shift A n q=m:=by unfold shift m;rw [succ_add A C,(C).addS]
  have hi:ltP A n (A.succ m):=(lt_succ_le A C _ _).mpr (add_ge_left A _ _)
  have hj:ltP A (shift A n q) (A.succ m):=by rw [hm];exact lt_self_succ A C _
  have hb:TermBinary A P op (A.succ m) r s (op u v):=
    ⟨n,shift A n q,hi,hj,by rw [(hcopy.1 n (le_refl A C _)).trans he1,
      (hcopy.2 q (lt_self_succ A C _)).trans he2]⟩
  have hnew:TermLocal A P (A.succ m) r s (op u v):=by
    rcases hop with rfl|rfl
    · exact Or.inr (Or.inr (Or.inl hb))
    · exact Or.inr (Or.inr (Or.inr hb))
  obtain ⟨r',s',ht',he'⟩:=term_append A P ht hnew
  exact ⟨A.succ m,r',s',ht',he'⟩

theorem guard_add {u v:A.α}(hu:TermGuard A P u)(hv:TermGuard A P v):TermGuard A P (addCodeM A u v):=
  guard_binary A P _ (Or.inl rfl) hu hv
theorem guard_mul {u v:A.α}(hu:TermGuard A P u)(hv:TermGuard A P v):TermGuard A P (mulCodeM A u v):=
  guard_binary A P _ (Or.inr rfl) hu hv

theorem numeral_guard {x u:A.α}(h:NumRel A P x u):TermGuard A P u:=by
  obtain ⟨a,b,hseq,he⟩:=h
  refine ⟨x,a,b,?_,he.symm⟩
  intro k hk
  rcases zero_or_succ A C k with rfl|⟨j,rfl⟩
  · exact Or.inl hseq.1
  · have hj:ltP A j x:=(succ_le_lt A C _ _).mp hk
    exact Or.inr (Or.inl ⟨j,lt_self_succ A C j,hseq.2 j hj⟩)

-- Strict standard soundness of the guard (no nonstandard term tree enters
-- the standard proof checker without a real finite syntax witness).
theorem guard_standard (c:Nat)(h:TermGuard StandardNat StandardNat_PA c):∃t:PATerm,gnumTerm t=c:=by
  obtain ⟨n,a,b,htrace,hc⟩:=h
  let N:=StandardNat;let Pn:=StandardNat_PA
  have hs (k:Nat)(hk:k≤n):∃t:PATerm,gnumTerm t=betaM N Pn a b k:=by
    induction k using Nat.strong_induction_on with
    | h k ih=>
      have h:=htrace k ((L2717.std_leP _ _).mpr hk)
      rcases h with h|⟨i,hi,he⟩|⟨i,j,hi,hj,he⟩|⟨i,j,hi,hj,he⟩
      · exact ⟨.zero,h.symm⟩
      · have hil:Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
        obtain ⟨t,ht⟩:=ih i hil (Nat.le_trans (Nat.le_of_lt hil) hk)
        exact ⟨.succ t,(congrArg (succCodeM N) ht).trans he.symm⟩
      · have hil:Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
        have hjl:Nat.lt j k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hj
        obtain ⟨u,hu⟩:=ih i hil (Nat.le_trans (Nat.le_of_lt hil) hk)
        obtain ⟨v,hv⟩:=ih j hjl (Nat.le_trans (Nat.le_of_lt hjl) hk)
        exact ⟨.add u v,(congrArg₂ (addCodeM N) hu hv).trans he.symm⟩
      · have hil:Nat.lt i k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hi
        have hjl:Nat.lt j k:=(ATG.PAResearch.L2693.std_ltP _ _).mp hj
        obtain ⟨u,hu⟩:=ih i hil (Nat.le_trans (Nat.le_of_lt hil) hk)
        obtain ⟨v,hv⟩:=ih j hjl (Nat.le_trans (Nat.le_of_lt hjl) hk)
        exact ⟨.mul u v,(congrArg₂ (mulCodeM N) hu hv).trans he.symm⟩
  obtain ⟨t,ht⟩:=hs n (Nat.le_refl n)
  exact ⟨t,ht.trans hc⟩

#print axioms term_local_transport
#print axioms term_copy_trace
#print axioms term_append
#print axioms guard_zero
#print axioms guard_succ
#print axioms guard_add
#print axioms guard_mul
#print axioms numeral_guard
#print axioms guard_standard
end ATG.PAResearch.L2733
