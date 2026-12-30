import TermFlatten3038
namespace A3038
open A3006
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.FullBoundedTransfer2446
open ATG.BinaryPVFOL ATG.BinaryPVFormation
noncomputable section
local notation "Bits" => PaperI.Native.Bits
set_option maxHeartbeats 1300000

inductive SOpen (n:Nat):Type
  | falsum
  | eq:STerm n→STerm n→SOpen n
  | le:STerm n→STerm n→SOpen n
  | not:SOpen n→SOpen n
  | and:SOpen n→SOpen n→SOpen n
  | or:SOpen n→SOpen n→SOpen n
  | imp:SOpen n→SOpen n→SOpen n

def holdsStd (S:Family){n:Nat}(x:Args n):SOpen n→Prop
  | .falsum=>False
  | .eq t u=>evalStd S t x=evalStd S u x
  | .le t u=>evalStd S t x≤evalStd S u x
  | .not p=>¬holdsStd S x p
  | .and p q=>holdsStd S x p∧holdsStd S x q
  | .or p q=>holdsStd S x p∨holdsStd S x q
  | .imp p q=>holdsStd S x p→holdsStd S x q

def holdsH (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(H:HFamily U g)
    {n:Nat}(x:Env (model U g C) n):SOpen n→Prop
  | .falsum=>False
  | .eq t u=>evalH U g C H t x=evalH U g C H u x
  | .le t u=>(model U g C).le (evalH U g C H t x) (evalH U g C H u x)
  | .not p=>¬holdsH U g C H x p
  | .and p q=>holdsH U g C H x p∧holdsH U g C H x q
  | .or p q=>holdsH U g C H x p∨holdsH U g C H x q
  | .imp p q=>holdsH U g C H x p→holdsH U g C H x q

def openKeys (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(H:HFamily U g)
    {n:Nat}(x:Env (model U g C) n):SOpen n→List (Key U g)
  | .falsum=>[]
  | .eq t u=>termKeys U g C H t x ++ termKeys U g C H u x
  | .le t u=>termKeys U g C H t x ++ termKeys U g C H u x
  | .not p=>openKeys U g C H x p
  | .and p q=>openKeys U g C H x p++openKeys U g C H x q
  | .or p q=>openKeys U g C H x p++openKeys U g C H x q
  | .imp p q=>openKeys U g C H x p++openKeys U g C H x q

theorem eq_event (U:Large Bits)(g:Nat→Routine)(x y:BCar U g):
    U.mem (fun a=>(x=y↔bchoose x a=bchoose y a)):=by
  classical
  by_cases h:x=y
  · subst y; exact U.mono (fun _ _=>⟨fun _=>rfl,fun _=>rfl⟩) U.whole
  · have hN:¬EqU U (bchoose x) (bchoose y):=by
      intro he
      apply h
      rw [←bchoose_eq x,←bchoose_eq y]
      exact (bqrep_eq _ _ _ _).mpr he
    exact U.mono (fun a ha=>⟨fun h'=>False.elim (h h'),fun h'=>False.elim (ha h')⟩) (large_not hN)

theorem le_event (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(x y:BCar U g):
    U.mem (fun a=>((model U g C).le x y↔bchoose x a≤bchoose y a)):=by
  classical
  by_cases h:(model U g C).le x y
  · exact U.mono (fun a ha=>⟨fun _=>ha,fun _=>h⟩) h
  · exact U.mono (fun a ha=>⟨fun h'=>False.elim (h h'),fun h'=>False.elim (ha h')⟩) (large_not h)

theorem demands_append_left (U:Large Bits)(g:Nat→Routine)(H:HFamily U g)(a:Bits)(S:Family)
    (ds es:List (Key U g))(h:demandsAt U g H a (ds++es) S):demandsAt U g H a ds S:=
  demand_mono U g H a S (fun k hk=>List.mem_append_left es hk) h

theorem demands_append_right (U:Large Bits)(g:Nat→Routine)(H:HFamily U g)(a:Bits)(S:Family)
    (ds es:List (Key U g))(h:demandsAt U g H a (ds++es) S):demandsAt U g H a es S:=
  demand_mono U g H a S (fun k hk=>List.mem_append_right ds hk) h

theorem open_agreement (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(H:HFamily U g)
    {n:Nat}(p:SOpen n)(x:Env (model U g C) n):
    U.mem (fun a=>∀ S:Family,demandsAt U g H a (openKeys U g C H x p) S→
      (holdsH U g C H x p↔holdsStd S (fun j=>bchoose (x j) a) p)):=by
  induction p with
  | falsum=>exact U.mono (fun _ _ _ _=>Iff.rfl) U.whole
  | eq t u=>
    apply U.mono _ (U.inter (eq_event U g (evalH U g C H t x) (evalH U g C H u x))
      (U.inter (term_agreement U g C H t x) (term_agreement U g C H u x)))
    intro a ha S h
    change (evalH U g C H t x=evalH U g C H u x)↔_
    rw [ha.1,ha.2.1 S (demands_append_left U g H a S _ _ h),ha.2.2 S (demands_append_right U g H a S _ _ h)]
    rfl
  | le t u=>
    apply U.mono _ (U.inter (le_event U g C (evalH U g C H t x) (evalH U g C H u x))
      (U.inter (term_agreement U g C H t x) (term_agreement U g C H u x)))
    intro a ha S h
    change ((model U g C).le (evalH U g C H t x) (evalH U g C H u x))↔_
    rw [ha.1,ha.2.1 S (demands_append_left U g H a S _ _ h),ha.2.2 S (demands_append_right U g H a S _ _ h)]
    rfl
  | not p hp=>
    apply U.mono _ hp
    intro a ha S h
    exact not_congr (ha S h)
  | and p q hp hq=>
    apply U.mono _ (U.inter hp hq)
    intro a ha S h
    exact and_congr (ha.1 S (demands_append_left U g H a S _ _ h)) (ha.2 S (demands_append_right U g H a S _ _ h))
  | or p q hp hq=>
    apply U.mono _ (U.inter hp hq)
    intro a ha S h
    exact or_congr (ha.1 S (demands_append_left U g H a S _ _ h)) (ha.2 S (demands_append_right U g H a S _ _ h))
  | imp p q hp hq=>
    apply U.mono _ (U.inter hp hq)
    intro a ha S h
    exact imp_congr (ha.1 S (demands_append_left U g H a S _ _ h)) (ha.2 S (demands_append_right U g H a S _ _ h))

/-- Every open sentence common to all genuine standard selectors holds
    for EVERY chosen model-valid selector family, with no coordinate
    choice of a global represented standard selector required. -/
theorem all_valid_open (U:Large Bits)(g:Nat→Routine)(C:BClosed U g)(H:HFamily U g)(hH:HValid U g H)
    {n:Nat}(p:SOpen n)(h:∀ S:Family,ValidFamily S→∀ x:Args n,holdsStd S x p)
    (x:Env (model U g C) n):holdsH U g C H x p:=by
  have hA:=open_agreement U g C H p x
  have hR:=finite_demands_realizable U g H hH (openKeys U g C H x p)
  by_contra hh
  apply U.proper
  apply U.mono _ (U.inter hA hR)
  intro a ha
  obtain ⟨S,hV,hD⟩:=ha.2
  exact hh ((ha.1 S hD).mpr (h S hV _))

#print axioms eq_event
#print axioms le_event
#print axioms open_agreement
#print axioms all_valid_open
end
end A3038
