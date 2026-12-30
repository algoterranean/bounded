import ActualBad2605
import BadPR2605
namespace ATG.PAResearch.L2605
open Primrec ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2573 ATG.PAResearch.L2589 ATG.PAResearch.L2597
local notation "S" => StandardNat
local notation "P" => StandardNat_PA
set_option maxHeartbeats 1200000

theorem actual_Bad_primrec : PrimrecPred (fun a:Nat×Nat×Nat=>NumericBad S P a.1 a.2.1 a.2.2) := by
  classical
  refine ⟨fun a=>Classical.propDecidable (NumericBad S P a.1 a.2.1 a.2.2),?_⟩
  apply badBool_PR.of_eq
  intro a
  apply Bool.eq_iff_iff.mpr
  rw [bad_bool_exact,decide_eq_true_eq]

-- Explicit standard finite rectangle verifier and its candidate minimality check.
def coverBool (K B:Nat):Bool :=
  (List.range K).all fun e=>
  (List.range K).all fun d=>
  if d=0 then true else (List.range B).any fun z=>badBool e d z

def leastBool (K B:Nat):Bool :=
  coverBool K B && (List.range B).all (fun b=> !(coverBool K b))

theorem cover_bool_exact (K B:Nat):coverBool K B=true↔Covers S P K B:=by
  unfold coverBool Covers
  simp only [List.all_eq_true,List.mem_range,std_lt,std_positive]
  constructor
  · intro h e d he hd hp
    have h0: d≠(0:Nat):=Nat.ne_of_gt hp
    have hh:=h e he d hd
    rw [if_neg h0,List.any_eq_true] at hh
    obtain ⟨z,hz,hbad⟩:=hh
    exact ⟨z,List.mem_range.mp hz,(bad_bool_exact _ _ _).mp hbad⟩
  · intro h e he d hd
    by_cases h0:d=0
    · simp [h0]
    · rw [if_neg h0,List.any_eq_true]
      obtain ⟨z,hz,hbad⟩:=h e d he hd (by omega)
      exact ⟨z,List.mem_range.mpr hz,(bad_bool_exact _ _ _).mpr hbad⟩

theorem least_bool_exact (K B:Nat):leastBool K B=true↔
    Arithmetic.feval S (windowEnv S B K) leastWindowD:=by
  unfold leastBool
  rw [Bool.and_eq_true,cover_bool_exact,leastWindow_eval S P,List.all_eq_true]
  constructor
  · rintro ⟨h,hp⟩
    refine ⟨h,?_⟩
    intro x hx hc
    have hh:=hp x (List.mem_range.mpr ((std_lt _ _).mp hx))
    rw [(cover_bool_exact _ _).mpr hc] at hh
    exact Bool.false_ne_true hh
  · rintro ⟨h,hp⟩
    refine ⟨h,?_⟩
    intro x hx
    have hh:=hp x ((std_lt _ _).mpr (List.mem_range.mp hx))
    cases hc:coverBool K x
    · rfl
    · exact False.elim (hh ((cover_bool_exact _ _).mp hc))

theorem coverBool_PR : Primrec₂ coverBool := by
  -- Parameters (((K,B),e),d), followed by numerical input z.
  have hScan : Primrec (fun a:((Nat×Nat)×Nat)×Nat=>
    (List.range a.1.1.2).any (fun z=>badBool a.1.2 a.2 z)):=by
    have hrec : Primrec (fun a:(((Nat×Nat)×Nat)×Nat)×Nat=>badBool a.1.1.2 a.1.2 a.2):=
      badBool_PR.comp (Primrec.pair (snd.comp (fst.comp fst))
        (Primrec.pair (snd.comp fst) snd))
    exact bounded_any_PR (snd.comp (fst.comp fst)) hrec
  have hd : Primrec (fun a:((Nat×Nat)×Nat)×Nat=>
      if a.2=0 then true else (List.range a.1.1.2).any (fun z=>badBool a.1.2 a.2 z)):=
    Primrec.ite (Primrec.eq.comp snd (const 0)) (const true) hScan
  have he := bounded_all_PR (fst.comp fst) hd
  exact bounded_all_PR fst he

theorem leastBool_PR : Primrec₂ leastBool :=
  Primrec.and.comp coverBool_PR
    (bounded_all_PR snd (Primrec.not.comp (coverBool_PR.comp (fst.comp fst) snd)))

theorem actual_least_graph_primrec :
    PrimrecPred (fun a:Nat×Nat=>Arithmetic.feval S (windowEnv S a.2 a.1) leastWindowD) := by
  classical
  refine ⟨fun a=>Classical.propDecidable (Arithmetic.feval S (windowEnv S a.2 a.1) leastWindowD),?_⟩
  apply (show Primrec (fun a:Nat×Nat=>leastBool a.1 a.2) from leastBool_PR).of_eq
  intro a
  apply Bool.eq_iff_iff.mpr
  rw [least_bool_exact,decide_eq_true_eq]

#print axioms actual_Bad_primrec
#print axioms cover_bool_exact
#print axioms least_bool_exact
#print axioms coverBool_PR
#print axioms leastBool_PR
#print axioms actual_least_graph_primrec
end ATG.PAResearch.L2605
