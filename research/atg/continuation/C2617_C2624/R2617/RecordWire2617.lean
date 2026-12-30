import Pattern2617
namespace ATG.PAResearch.R2617
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.R2585
open ATG.PAResearch.R2601 ATG.PAResearch.R2609 EFNative2545
open Arithmetic (feval beta push teval)
variable (A:Arithmetic)(P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0

-- Each accepted original inference record has standard fixed arity <=3
-- and premise count <=2. Actual wire fields are still internal PA numbers.
inductive ReadVals (w b:A.α):A.α→List A.α→A.α→Prop where
  | nil (u):ReadVals w b u [] u
  | cons {u p r x xs}:NatField A P w b u x p→ReadVals w b p xs r→ReadVals w b u (x::xs) r

theorem readVals_unique (w b:A.α)(xs ys:List A.α)(u r s:A.α)
    (hl:xs.length=ys.length)(h:ReadVals A P w b u xs r)(h':ReadVals A P w b u ys s):
    xs=ys∧r=s:=by
  induction h generalizing ys s with
  | nil u=>have hy:ys=[]:=List.length_eq_zero_iff.mp hl.symm
           subst ys;cases h';exact ⟨rfl,rfl⟩
  | @cons u p r x xs hx hxs ih=>
    cases h' with
    | nil=>simp at hl
    | @cons u' p' s y ys hy hys=>
      obtain ⟨he,hp⟩:=nat_field_unique A P w b _ _ _ _ _ hx hy
      subst y;subst p'
      have hlen:xs.length=ys.length:=by simpa using hl
      obtain ⟨hxs,hrs⟩:=ih _ _ hlen hys
      exact ⟨congrArg (List.cons x) hxs,hrs⟩

theorem readVals_nil_iff (w b u r:A.α):ReadVals A P w b u [] r↔u=r:=by
  constructor
  · intro h;cases h;rfl
  · intro h;subst r;exact ReadVals.nil _

theorem readVals_cons_iff (w b u r x:A.α)(xs:List A.α):
    ReadVals A P w b u (x::xs) r↔∃p,NatField A P w b u x p∧ReadVals A P w b p xs r:=by
  constructor
  · intro h;cases h with | cons hx hs=>exact ⟨_,hx,hs⟩
  · rintro ⟨p,hx,hs⟩;exact ReadVals.cons hx hs

-- Exact fixed-field chain in pure arithmetic, recursively compiling
-- the finitely many wire fields, not unfolding an internal count.
-- Slot grammar: w0,b1,start2,end3, values from 4 onward.
def readTailMap : TS
  | 0=>.var 1 | 1=>.var 2 | 2=>.var 0 | 3=>.var 4 | j+4=>.var (j+6)

def readSlotsD : Nat→DFormula
  | 0=>.eq (.var 2) (.var 3)
  | n+1=>.ex (dand (natAt (.var 1) (.var 2) (.var 3) (.var 5) (.var 0))
      (substF readTailMap (readSlotsD n)))

def readSlotsEnv (w b u r:A.α)(xs:List A.α):A.Env
  | 0=>w | 1=>b | 2=>u | 3=>r | j+4=>xs[j]?.getD A.zero

theorem readSlots_eval (w b u r:A.α)(xs:List A.α):
    feval E (readSlotsEnv A w b u r xs) (readSlotsD xs.length)↔ReadVals A P w b u xs r:=by
  induction xs generalizing u with
  | nil=>exact (readVals_nil_iff A P _ _ _ _).symm
  | cons x xs ih=>
      change (∃p,feval E (push p (readSlotsEnv A w b u r (x::xs))) (dand _ _))↔_
      have hm(p:A.α):Arithmetic.envT E (push p (readSlotsEnv A w b u r (x::xs))) readTailMap=
        readSlotsEnv A w b p r xs:=by
        funext j;rcases j with _|_|_|_|j <;> rfl
      simp only [Arithmetic.dand_eval,natAt_eval A P,Arithmetic.substF_eval,hm,ih]
      exact (readVals_cons_iff A P _ _ _ _ _ _).symm

def readValsArgs (w b u r:PATerm)(xs:List PATerm):TS
  | 0=>w | 1=>b | 2=>u | 3=>r | j+4=>xs[j]?.getD .zero

def readValsD (w b u r:PATerm)(xs:List PATerm):DFormula :=
  substF (readValsArgs w b u r xs) (readSlotsD xs.length)

theorem readValsD_eval (ρ:A.Env)(w b u r:PATerm)(xs:List PATerm):
    feval E ρ (readValsD w b u r xs)↔
      ReadVals A P (teval E ρ w) (teval E ρ b) (teval E ρ u)
        (xs.map (teval E ρ)) (teval E ρ r):=by
  unfold readValsD
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT E ρ (readValsArgs w b u r xs)=
    readSlotsEnv A (teval E ρ w) (teval E ρ b) (teval E ρ u) (teval E ρ r) (xs.map (teval E ρ)):=by
    funext j
    rcases j with _|_|_|_|j <;> try rfl
    change teval E ρ (xs[j]?.getD .zero)=((xs.map (teval E ρ))[j]?).getD A.zero
    rw [List.getElem?_map]
    cases xs[j]? <;> rfl
  rw [hm]
  have hl:(xs.map (teval E ρ)).length=xs.length:=List.length_map _
  have hh:=readSlots_eval A P (teval E ρ w) (teval E ρ b) (teval E ρ u) (teval E ρ r) (xs.map (teval E ρ))
  rwa [hl] at hh

-- Native literal-field output and exact rule-count prefix. Each rule's
-- standard fixed arity is read from unchanged EFNative2545.rules.
def recordVals (r:Nat)(hr:r<rules.size)(o p0 p1 e0 e1 e2:A.α):List A.α :=
  [o,numA A r,numA A rules[r].2.1.length] ++
  [p0,p1].take rules[r].2.1.length ++ [e0,e1,e2].take rules[r].1

def recordTerms (r:Nat)(hr:r<rules.size)(o p0 p1 e0 e1 e2:PATerm):List PATerm :=
  [o,numT r,numT rules[r].2.1.length] ++
  [p0,p1].take rules[r].2.1.length ++ [e0,e1,e2].take rules[r].1

theorem recordTerms_eval (ρ:A.Env)(r:Nat)(hr:r<rules.size)(o p0 p1 e0 e1 e2:PATerm):
    (recordTerms r hr o p0 p1 e0 e1 e2).map (teval E ρ)=
      recordVals A r hr (teval E ρ o) (teval E ρ p0) (teval E ρ p1)
        (teval E ρ e0) (teval E ρ e1) (teval E ρ e2):=by
  unfold recordTerms recordVals
  simp only [List.map_append,List.map_cons,List.map_nil,numT_eval A P,List.map_take]

-- The exact original header and all fixed arity premise/env fields are
-- decoded, every field is physically paid, values/endpoints are not assumed.
def inferenceWireD (r:Nat)(hr:r<rules.size)(w b u e o p0 p1 e0 e1 e2:PATerm):DFormula :=
  readValsD w b u e (recordTerms r hr o p0 p1 e0 e1 e2)

theorem inferenceWireD_eval (ρ:A.Env)(r:Nat)(hr:r<rules.size)(w b u e o p0 p1 e0 e1 e2:PATerm):
    feval E ρ (inferenceWireD r hr w b u e o p0 p1 e0 e1 e2)↔
      ReadVals A P (teval E ρ w) (teval E ρ b) (teval E ρ u)
        (recordVals A r hr (teval E ρ o) (teval E ρ p0) (teval E ρ p1)
          (teval E ρ e0) (teval E ρ e1) (teval E ρ e2)) (teval E ρ e):=by
  unfold inferenceWireD
  rw [readValsD_eval A P,recordTerms_eval A P]

#print axioms readVals_unique
#print axioms readValsD_eval
#print axioms inferenceWireD_eval

-- Schema arities/counts are checked on the actual 31-rule array, not assumed.
theorem actual_rule_arity (r:Nat)(hr:r<rules.size):
    rules[r].1≤3∧rules[r].2.1.length≤2 := by
  have hc:r<31:=hr
  have hh:r=0∨r=1∨r=2∨r=3∨r=4∨r=5∨r=6∨r=7∨r=8∨r=9∨r=10∨r=11∨r=12∨r=13∨r=14∨r=15∨r=16∨r=17∨r=18∨r=19∨r=20∨r=21∨r=22∨r=23∨r=24∨r=25∨r=26∨r=27∨r=28∨r=29∨r=30:=by omega
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [rules]

theorem readVals_paid (w b:A.α)(xs:List A.α)(u r:A.α)
    (h:ReadVals A P w b u xs r)(hb:leP A u b):
    leP A (A.add u (numA A xs.length)) r∧leP A r b:=by
  induction h with
  | nil u=>
    change leP A (A.add u A.zero) u∧leP A u b
    rw [(C0).add0]
    exact ⟨ATG.PAResearch.L2525.le_refl A C0 _,hb⟩
  | @cons u p r x xs hx hxs ih=>
    obtain ⟨hup,hpb⟩:=field_cursor_advance A P _ _ _ _ _ hx
    obtain ⟨hcount,hr⟩:=ih hpb
    refine ⟨?_,hr⟩
    have he:leP A (A.succ u) p:=(succ_le_lt A C0 _ _).mpr hup
    have hmono:leP A (A.add (A.succ u) (numA A xs.length)) (A.add p (numA A xs.length)):=by
      rw [add_comm A C0 (A.succ u),add_comm A C0 p]
      exact add_mono_left A C0 _ _ _ he
    change leP A (A.add u (A.succ (numA A xs.length))) r
    rw [(C0).addS,←succ_add A C0]
    exact le_trans A C0 _ _ _ hmono hcount

#print axioms actual_rule_arity
#print axioms readVals_paid
end ATG.PAResearch.R2617
