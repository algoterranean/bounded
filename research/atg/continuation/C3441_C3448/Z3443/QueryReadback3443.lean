import GrammarReady3435
import ReadPayload3428
namespace ATG.PAResearch.Z3443
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3417 ATG.PAResearch.A3425 ATG.PAResearch.Z3427
open ATG.PAResearch.D3356 ATG.PAResearch.D3428 ATG.PAResearch.Z3435
open ATG.PAResearch.ROOT3423 ATG.PAResearch.ROOT3431 PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval teval)
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
-- Free [i,q,b,n,T,row,mx,W]. Read the low bit of the actual trit pair
-- at the raw payload address, with no reference to F.
def copiedPayloadD:DFormula:=
  bitD (.var 7) (.succ (cellT (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (coeffT3356 1)
    (.add (.succ (.succ (.var 6))) (.var 0))))
def copiedEnv(q b n T row mx W:A.α):A.Env:=
  Arithmetic.push q (Arithmetic.push b (Arithmetic.push n (Arithmetic.push T
    (Arithmetic.push row (Arithmetic.push mx (fun _=>W))))))

include P in
theorem copiedPayloadExact3443(q b n T row mx W i:A.α):
    feval E (Arithmetic.push i (copiedEnv A q b n T row mx W)) copiedPayloadD↔
    (M).bit (sc M (sCellAt M q b n T row (num M 1) (A.add (queryBase3431 A mx) i))) W:=by
  simp only [copiedPayloadD,bitD_internal E H Q,Arithmetic.teval,cellTExact A P,coeffTExact3356 A P]
  rw [scEq3005 A P]
  rfl

include P in
theorem tritLow3443(W pos:A.α)(v:Bool)(hp:pairAtI M W pos (if v then num M 1 else A.zero)):
    ((M).bit (sc M pos) W↔v=true):=by
  cases v <;> simp only [Bool.false_eq_true,if_false,if_true] at hp ⊢
  · unfold pairAtI at hp
    rcases hp with h|h|h
    · exact iff_false_intro h.2.2
    · have he:num M 1=A.zero:=(show num M 1=(M).one from zero_add A C _).trans h.1.symm
      exact False.elim (nOneNe A P he)
    · have he:=numInj2981 A P (show num M 0=num M 2 from h.1)
      omega
  · unfold pairAtI at hp
    rcases hp with h|h|h
    · exact False.elim (nOneNe A P h.1)
    · exact iff_true_intro h.2.2
    · have he:=numInj2981 A P h.1
      omega

include P in
theorem queryPayloadBits3443(q b n T row mx F W:A.α)(h:GrammarTape3435 A P q b n T row mx F W):
    ∀i,ltP A i n→(feval E (Arithmetic.push i (copiedEnv A q b n T row mx W)) copiedPayloadD↔(M).bit i F):=by
  intro i hi
  rw [copiedPayloadExact3443 A P]
  classical
  by_cases hf:(M).bit i F
  · have hh:=h.payload i hi
    rw [if_pos hf] at hh
    have hb:=tritLow3443 A P W _ true hh
    exact ⟨fun _=>hf,fun _=>hb.mpr rfl⟩
  · have hh:=h.payload i hi
    rw [if_neg hf] at hh
    have hb:=tritLow3443 A P W _ false hh
    simpa [hf] using hb

-- The actual copied payload exists as an internal numeric marked word.
-- Its bits are computed solely from tape row, not from the original F.
def QueryReadback3443(q b n T row mx W V:A.α):Prop:=
  (M).length V=A.succ n∧(M).bit n V∧∀i,ltP A i n→
    ((M).bit i V↔(M).bit (sc M (sCellAt M q b n T row (num M 1) (A.add (queryBase3431 A mx) i))) W)

include P in
theorem actualQueryReadback3443(q b n T row mx W:A.α):
    ∃V,QueryReadback3443 A P q b n T row mx W V:=by
  obtain ⟨V,hl,hb,hm⟩:=actual_marked_comprehension A P copiedPayloadD n (copiedEnv A q b n T row mx W)
  exact ⟨V,hl,hm,fun i hi=>(hb i hi).trans (copiedPayloadExact3443 A P _ _ _ _ _ _ _ _)⟩

include P in
theorem queryReadbackUnique3443(q b n T row mx W U V:A.α)
    (hu:QueryReadback3443 A P q b n T row mx W U)(hv:QueryReadback3443 A P q b n T row mx W V):U=V:=by
  exact markedReadbackUnique3428 A P n U V hu.1 hv.1 (fun i hi=>(hu.2.2 i hi).trans (hv.2.2 i hi).symm)

include P in
theorem queryReadbackEqual3443(q b n T row mx F W V:A.α)
    (hlen:(M).length F=A.succ n)(h:GrammarTape3435 A P q b n T row mx F W)
    (hv:QueryReadback3443 A P q b n T row mx W V):V=F:=by
  apply markedReadbackUnique3428 A P n V F hv.1 hlen
  intro i hi
  exact (hv.2.2 i hi).trans ((copiedPayloadExact3443 A P q b n T row mx W i).symm.trans
    (queryPayloadBits3443 A P q b n T row mx F W h i hi))

#print axioms copiedPayloadExact3443
#print axioms tritLow3443
#print axioms queryPayloadBits3443
#print axioms actualQueryReadback3443
#print axioms queryReadbackUnique3443
#print axioms queryReadbackEqual3443
end ATG.PAResearch.Z3443
