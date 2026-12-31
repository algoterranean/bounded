import TokenEntry3410
namespace ATG.PAResearch.L3410
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3402
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- Actual empty raw CNF (n=0), on the native token scanner entry
-- state20. Right marker on input, empty candidate left sentinel.
def StdEmptyVerifier3410(raw:List Bool)(q b:Nat):Prop:=
  StdVerifyRow3410 raw q b 20 3 2 25 2 2 1∧
  StdVerifyRow3410 raw q b 25 3 2 q 2 1 1

include P in
theorem emptyTokenYes3410(raw:List Bool)(q b:Nat)(hq:25<q)
    (T i W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) A.zero T T (embedWord2973 A raw) W F)
    (hi:ltP A (sc M i) T)(ho:leP A (M).one T)
    (hBase:VerifierFrame3410 A P (num M q) (num M b) A.zero T i W (num M 20) (M).one A.zero)
    (hTable:StdEmptyVerifier3410 raw q b):
    VerifierFrame3410 A P (num M q) (num M b) A.zero T (sc M i) W (num M 25) (M).one (M).one∧
    VerifierFrame3410 A P (num M q) (num M b) A.zero T (sc M (sc M i)) W (num M q) (M).one (M).one:=by
  have hi0:ltP A i T:=lt_le_trans A C _ _ _ (by rw [scEq3005 A P];exact lt_self_succ A C _) (lt_le A _ _ hi)
  have he:sc M A.zero=(M).one:=zero_add A C _
  have hSym:inputSymbolI M A.zero (M).one (num M 3) F:=Or.inr (Or.inl ⟨he.symm,rfl⟩)
  have hIP:leP A (M).one (sc M A.zero):=by rw [he];exact le_refl A C _
  have hIM:inputMoveI M (M).one (M).one (num M 1) (sc M A.zero):=by rw [←oneNum3370 A P];exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  have hMR:moveI M A.zero (M).one (num M 2):=Or.inr (Or.inr ⟨rfl,he.symm⟩)
  have h1:=verifyMarkerStep3410 A P raw q b 20 3 25 2 1 (by omega) (by omega)
    A.zero T i (M).one (M).one A.zero (M).one W F hTrace hi0 (zero_le A C _) hIP hSym (Or.inl rfl) hBase hTable.1 hMR hIM
  have hMS:moveI M (M).one (M).one (num M 1):=by rw [←oneNum3370 A P];exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  have h2:=verifyMarkerStep3410 A P raw q b 25 3 q 1 1 hq (by omega)
    A.zero T (sc M i) (M).one (M).one (M).one (M).one W F hTrace hi ho hIP hSym (Or.inr rfl) h1 hTable.2 hMS hIM
  exact ⟨h1,h2⟩

-- Terminal states freeze in THIS genuine physical grid, rather than a
-- newly patched hypothetical grid. Used to rule out earlier terminal.
include P in
theorem terminalPersists3410(q b n T i st e W F:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)
    (hi:ltP A i T)(hStB:leP A st (sc M q))(hTerminal:leP A q st)
    (hSt:(M).bit (stateAtI M q b n T i st) W):
    (M).bit (stateAtI M q b n T (sc M i) st) W:=by
  obtain ⟨s,hs,hb,_,hFreeze⟩:=(dynStepExact M q b n T i e W F).mp (hTrace.step i hi)
  obtain ⟨p,_,hU⟩:=(hTrace.shape i (lt_le A _ _ hi)).1
  have he:s=st:=((hU s hs).mp hb).trans ((hU st hStB).mp hSt).symm
  subst s
  have hw:leP A (headBase2973 A P q n) (wholeRowSizeI M q n T):=by
    change leP A (headBase2973 A P q n) (width2965 A P q n T)
    rw [widthExact2965 A P]
    exact le_trans A C _ _ _ (headBaseLe2973 A P q n T) (add_ge_left A _ _)
  have hlt:ltP A st (wholeRowSizeI M q n T):=
    lt_le_trans A C _ _ _ (stateOffBelow3245 A P q n T st hStB) hw
  exact (hFreeze hTerminal st (lt_le A _ _ hlt) ((strictPA3085 A P _ _).mpr hlt)).mp hSt

-- Finite exterior iteration of the verified terminal freeze, sufficient
-- for actual empty-CNF first-terminal row at fixed standard 15.
include P in
theorem terminalPersistsNum3410(q b n T st e W F:A.α)
    (hTrace:PrefixGood3253 A P q b n T T e W F)(k d:Nat)
    (hEnd:leP A (num M (k+d)) T)(hStB:leP A st (sc M q))(hTerminal:leP A q st)
    (hSt:(M).bit (stateAtI M q b n T (num M k) st) W):
    (M).bit (stateAtI M q b n T (num M (k+d)) st) W:=by
  induction d with
  | zero=>simpa using hSt
  | succ d ih=>
    have hlt:ltP A (num M (k+d)) T:=lt_le_trans A C _ _ _ (numLt3362 A P (k+d) (k+(d+1)) (by omega)) hEnd
    have hPrev:=ih (lt_le A _ _ hlt)
    have hNext:=terminalPersists3410 A P q b n T (num M (k+d)) st e W F hTrace hlt hStB hTerminal hPrev
    rw [scNum3370 A P] at hNext
    exact hNext
#print axioms emptyTokenYes3410
#print axioms terminalPersists3410
#print axioms terminalPersistsNum3410
end ATG.PAResearch.L3410
