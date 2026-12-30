import WordBinding
namespace D2594
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCompare
open ATG.BinaryPVIteration ATG.BinaryPVSelect D2554.Formed D2586
noncomputable section
set_option maxHeartbeats 3000000

-- Stop after exactly paid numeric token count L even if notation
-- recursion is invoked with a longer clock in the bound proof.
def boundedStep : Code 5:=.compose
  (chooseT (leT (succ (.var 1)) (.var 4))
     (.app parserStep ![.var 0,.var 1,.var 2,.var 3]) (.var 0))
def boundedLoop : Code 4:=iterCode (.compose z) boundedStep (.compose (stateCap (.var 2)))
def rawProducer : Code 3:=.compose
  (.app boundedLoop ![indexClockT (.var 0) (.var 2),.var 0,.var 1,.var 2])

def paidInvariant (x s L:Nat):Prop:=
  ∀ j≤L,allFields s (wordTrace x s j) ∧ (wordTrace x s j).count≤s.size ∧
    2*(wordTrace x s j).name+(wordTrace x s j).sign≤s.size

theorem boundedStep_exact (p j x s L:Nat):
  evalCode boundedStep (stepArgs p j ![x,s,L])=
    if j < L then evalCode parserStep (stepArgs p j ![x,s]) else p:=by
  let e:=stepArgs p j ![x,s,L]
  change evalTerm (chooseT (leT (succ (.var 1)) (.var 4))
     (.app parserStep ![.var 0,.var 1,.var 2,.var 3]) (.var 0)) e=_
  rw [chooseT_eval,D2578.leT_eval]
  change (if (if j+1≤L then 1 else 0)=0 then p else
    evalCode parserStep (fun k=>evalTerm (![.var 0,.var 1,.var 2,.var 3] k) e))=_
  rw [eval4]
  change (if (if j+1≤L then 1 else 0)=0 then p else evalCode parserStep ![p,j,x,s])=_
  by_cases h:j < L
  · simp [Nat.succ_le_of_lt h,h]
    have he:(![p,j,x,s]:Args 4)=stepArgs p j ![x,s]:=by
      funext k;cases k using Fin.cases with
      | zero=>rfl
      | succ k=>cases k using Fin.cases with
        | zero=>rfl
        | succ k=>cases k using Fin.cases with
          | zero=>rfl
          | succ k=>rw [Fin.eq_zero k];rfl
    rw [he]
  · have h':¬j+1≤L:=by omega
    simp [h,h']

theorem bounded_stage (x s L:Nat)(H:paidInvariant x s L)(j:Nat):
  stage (.compose z) boundedStep ![x,s,L] j=encode s (wordTrace x s (min j L)):=by
  induction j with
  | zero=>rfl
  | succ j ih=>
    change evalCode boundedStep (stepArgs (stage (.compose z) boundedStep ![x,s,L] j) j ![x,s,L])=_
    rw [ih,boundedStep_exact]
    by_cases h:j < L
    · rw [if_pos h,Nat.min_eq_left (by omega:j≤L),Nat.min_eq_left (by omega:j+1≤L)]
      obtain ⟨ha,hb,hc⟩:=H j (by omega)
      exact parserStep_exact x s j _ ha hb hc
    · rw [if_neg h,Nat.min_eq_right (by omega:L≤j),Nat.min_eq_right (by omega:L≤j+1)]

theorem rawProducer_exact (x s L:Nat)(hL:L≤x.size)(H:paidInvariant x s L):
  evalCode rawProducer ![x,s,L]=encode s (wordTrace x s L):=by
  let clock:=evalTerm (indexClockT (.var 0) (.var 2)) ![x,s,L]
  have hclock:clock.size=L:=by
    rw [show clock=evalTerm (indexClockT (.var 0) (.var 2)) ![x,s,L] from rfl,indexClock_exact]
    change min x.size L=L
    exact Nat.min_eq_right hL
  change evalCode boundedLoop (fun j=>evalTerm (![indexClockT (.var 0) (.var 2),.var 0,.var 1,.var 2] j) ![x,s,L])=_
  rw [eval4]
  have he:(![clock,x,s,L]:Args 4)=push clock ![x,s,L]:=by
    funext j;cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>rw [Fin.eq_zero j];rfl
  change evalCode boundedLoop ![clock,x,s,L]=_
  rw [he,boundedLoop,iter_eval]
  · rw [bounded_stage x s L H,hclock,Nat.min_self]
  · intro d
    rw [bounded_stage x s L H]
    have hcap:evalCode (.compose (stateCap (.var 2))) (push d ![x,s,L])=(radix s)^7:=by
      exact stateCap_exact (.var 2) (push d ![x,s,L])
    rw [hcap]
    obtain ⟨hfields,_,_⟩:=H (min d.size L) (Nat.min_le_right _ _)
    exact (D2570.pack_bound (Nat.pow_pos (by decide)) hfields).le

/-- Native accepted raw word, exact token count, and paid prefix-state
    bounds imply the actual formed producer reaches its original initial
    packed occurrence DB (including maxVar and count). These prefix
    arithmetic bounds are explicit, not an assumed parser-correctness or
    arbitrary output oracle. -/
theorem native_formed_initial {x:Nat}{db:List NativeERSound2537.Clause}
    (h:NativeERSound2537.parseRaw x.bits=some db)(s:Nat):
    ∃ L,x.size=3*L+1 ∧ (paidInvariant x s L →
      evalCode rawProducer ![x,s,L]=encode s (ready (NativeERSound2537.maxVar db)
        db.length (D2570.pack (B s) (db.map D2570.clauseMask)))):=by
  obtain ⟨ts,ht,hscan⟩:=native_wordTrace h s
  refine ⟨ts.length,ht,?_⟩
  intro H
  rw [rawProducer_exact x s ts.length (by omega) H,hscan]

#print axioms boundedStep_exact
#print axioms bounded_stage
#print axioms rawProducer_exact
#print axioms native_formed_initial
end
end D2594
