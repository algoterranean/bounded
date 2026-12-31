import AllPad3347
namespace ATG.PAResearch.Z3347Repeat
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331 ATG.PAResearch.Z3339 ATG.PAResearch.Z3347
open ATG.TwoSorted PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixReverse
open PaperI.PrefixReverse.Z3331 PaperI.PrefixReverse.Z3347
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open Arithmetic (feval teval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P
local notation "HV" => literalPAV03205 A P
local notation "B" => basic_facts M HV (fun _=>A.zero)

def RepeatStream3347(F N k j c:A.α):Prop:=
  GlobalRawCode M F N j c∨∃r off,ltP A r k∧j=A.add (A.add N (A.mul (num M 8) r)) off∧TautLocal3347 M off c

include P in
theorem repeat_zero3347(F N j c:A.α):
    RepeatStream3347 A P F N A.zero j c↔GlobalRawCode M F N j c:=by
  constructor
  · rintro (h|⟨r,off,hr,_,_⟩)
    · exact h
    · exact False.elim (not_lt_zero A C _ hr)
  · exact Or.inl

include P in
theorem repeat_succ3347(F N k j c:A.α):
    RepeatStream3347 A P F N (A.succ k) j c↔
      appendStream3331 (RepeatStream3347 A P F N k) (TautLocal3347 M) (A.add N (A.mul (num M 8) k)) j c:=by
  constructor
  · rintro (h|⟨r,off,hr,hj,hu⟩)
    · exact Or.inl (Or.inl h)
    · rcases (lt_succ_cases A C r k).mp hr with hlt|he
      · exact Or.inl (Or.inr ⟨r,off,hlt,hj,hu⟩)
      · subst r;exact Or.inr ⟨off,hj,hu⟩
  · rintro (h|⟨off,hj,hu⟩)
    · rcases h with h|⟨r,off,hr,hj,hu⟩
      · exact Or.inl h
      · exact Or.inr ⟨r,off,lt_trans A C _ _ _ hr (lt_self_succ A C k),hj,hu⟩
    · exact Or.inr ⟨k,off,lt_self_succ A C k,hj,hu⟩

-- Free c,j,N,F,k; bind r,off in second branch. Actual fixed token
-- relation, rather than merely equivalent SAT functionality.
def repeatOldMap3347:TS | 0=>.var 0 | 1=>.var 1 | 2=>.var 2 | _=>.var 3
def repeatTautMap3347:TS | 0=>.var 2 | _=>.var 0
def repeatD3347:DFormula:=
  dor (substF repeatOldMap3347 rawTokenD3101)
    (.ex (.ex (dand (dlt (.var 1) (.var 6))
      (dand (.eq (.var 3) (.add (.add (.var 4) (.mul (nTerm3101 8) (.var 1))) (.var 0)))
        (substF repeatTautMap3347 tautD3347)))))

def repeatEnv3347(c j N F k:A.α):A.Env:=
  Arithmetic.push c (Arithmetic.push j (Arithmetic.push N (Arithmetic.push F (fun _=>k))))

include P in
theorem repeatD_exact3347(c j N F k:A.α):
    feval E (repeatEnv3347 A c j N F k) repeatD3347↔RepeatStream3347 A P F N k j c:=by
  unfold repeatD3347 RepeatStream3347
  rw [Arithmetic.dor_eval,Arithmetic.substF_eval]
  have ho:Arithmetic.envT E (repeatEnv3347 A c j N F k) repeatOldMap3347=tokenEnv3101 A c j N F:=by
    funext i;rcases i with _|_|_|i<;>rfl
  rw [ho,rawTokenDExact3101 A P]
  apply or_congr Iff.rfl
  change (∃r off,feval E (Arithmetic.push off (Arithmetic.push r (repeatEnv3347 A c j N F k))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,Arithmetic.dlt_eval E H,Arithmetic.substF_eval]
  have hu(r off:A.α):Arithmetic.envT E (Arithmetic.push off (Arithmetic.push r (repeatEnv3347 A c j N F k))) repeatTautMap3347=tautEnv3347 A c off:=by
    funext i;cases i<;>rfl
  apply exists_congr;intro r
  apply exists_congr;intro off
  rw [hu r off,tautD_exact3347 A P]
  simp only [Arithmetic.feval,Arithmetic.teval,repeatEnv3347,Arithmetic.push,nTermEval3101 A P]
  rfl

def ExactPad3347(F N k W:A.α):Prop:=
  PadPacket3347 A P F N k W∧
  ∀j c,GlobalRawCode M W (A.add N (A.mul (num M 8) k)) j c↔RepeatStream3347 A P F N k j c

-- Free W,k,F,N, bind j,c; actual global token relation iff literal expected
-- repeated token relation on the original raw formula.
def observedMap3347:TS
  | 0=>.var 0 | 1=>.var 1
  | 2=>.add (.var 5) (.mul (nTerm3101 8) (.var 3))
  | _=>.var 2
def expectedMap3347:TS
  | 0=>.var 0 | 1=>.var 1 | 2=>.var 5 | 3=>.var 4 | _=>.var 3
def exactTokenD3347:DFormula:=
  .all (.all (iff3101 (substF observedMap3347 rawTokenD3101) (substF expectedMap3347 repeatD3347)))

def exactPadD3347:DFormula:=
  .ex (dand (dand (headD3339 (.var 0) tokenCountTerm3347)
    (dand (validD3339 (.var 0)) (iff3101 (satD3347 (.var 0)) (satD3347 (.var 2)))))
    exactTokenD3347)

include P in
theorem exactTokenD_exact3347(W k F N:A.α):
    feval E (Arithmetic.push W (padEnv3347 A k F N)) exactTokenD3347↔
    ∀j c,GlobalRawCode M W (A.add N (A.mul (num M 8) k)) j c↔RepeatStream3347 A P F N k j c:=by
  unfold exactTokenD3347
  change (∀j c,feval E (Arithmetic.push c (Arithmetic.push j (Arithmetic.push W (padEnv3347 A k F N)))) (iff3101 _ _))↔_
  apply forall_congr';intro j
  apply forall_congr';intro c
  unfold iff3101
  rw [Arithmetic.dand_eval]
  change ((feval E _ (substF _ _)→feval E _ (substF _ _))∧(feval E _ (substF _ _)→feval E _ (substF _ _)))↔_
  simp only [Arithmetic.substF_eval]
  have hO:Arithmetic.envT E (Arithmetic.push c (Arithmetic.push j (Arithmetic.push W (padEnv3347 A k F N)))) observedMap3347=
      tokenEnv3101 A c j (A.add N (A.mul (num M 8) k)) W:=by
    funext i;rcases i with _|_|_|i
    · rfl
    · rfl
    · change A.add N (A.mul (teval E _ (nTerm3101 8)) k)=_
      rw [nTermEval3101 A P]
      rfl
    · rfl
  have hE:Arithmetic.envT E (Arithmetic.push c (Arithmetic.push j (Arithmetic.push W (padEnv3347 A k F N)))) expectedMap3347=
      repeatEnv3347 A c j N F k:=by
    funext i;rcases i with _|_|_|_|i<;>rfl
  simp only [hO,hE,rawTokenDExact3101 A P,repeatD_exact3347 A P]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

include P in
theorem exactPadD_exact3347(k F N:A.α):
    feval E (padEnv3347 A k F N) exactPadD3347↔∃W,ExactPad3347 A P F N k W:=by
  unfold exactPadD3347 ExactPad3347 PadPacket3347
  change (∃W,feval E (Arithmetic.push W (padEnv3347 A k F N)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,headD_exact3339 A P,validD_exact3339 A P,exactTokenD_exact3347 A P]
  have ht(W:A.α):teval E (Arithmetic.push W (padEnv3347 A k F N)) tokenCountTerm3347=
      A.add N (A.mul (num M 8) k):=by
    unfold tokenCountTerm3347;change A.add N (A.mul (teval E _ (nTerm3101 8)) k)=_
    rw [nTermEval3101 A P]
  simp only [ht]
  have hb(W:A.α):feval E (Arithmetic.push W (padEnv3347 A k F N)) (iff3101 (satD3347 (.var 0)) (satD3347 (.var 2)))↔
      (NumericSat A P W↔NumericSat A P F):=by
    unfold iff3101
    rw [Arithmetic.dand_eval]
    change ((feval E _ (satD3347 (.var 0))→feval E _ (satD3347 (.var 2)))∧
      (feval E _ (satD3347 (.var 2))→feval E _ (satD3347 (.var 0))))↔_
    simp only [satD_exact3347 A P]
    exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
  constructor
  · rintro ⟨W,⟨h0,hv,hb'⟩,he⟩
    exact ⟨W,⟨h0,(validRaw_at3339 A P _ _ h0).mp hv,(hb W).mp hb'⟩,he⟩
  · rintro ⟨W,⟨h0,hg,hb'⟩,he⟩
    exact ⟨W,⟨h0,(validRaw_at3339 A P _ _ h0).mpr hg,(hb W).mpr hb'⟩,he⟩

include P in
theorem exactPad_iterate3347(F N k:A.α)(hF:@RawHead3331 M F N)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N):
    ∃W,ExactPad3347 A P F N k W:=by
  let ρ:A.Env:=Arithmetic.push F (fun _=>N)
  have hb:feval E (Arithmetic.push A.zero ρ) exactPadD3347:=by
    apply (exactPadD_exact3347 A P _ F N).mpr
    refine ⟨F,?_⟩
    unfold ExactPad3347 PadPacket3347
    rw [(C).mul0,(C).add0]
    exact ⟨⟨hF,hg,Iff.rfl⟩,fun j c=>(repeat_zero3347 A P F N j c).symm⟩
  have hs(j:A.α)(hj:feval E (Arithmetic.push j ρ) exactPadD3347):
    feval E (Arithmetic.push (A.succ j) ρ) exactPadD3347:=by
    obtain ⟨W,⟨h0,hgW,hSat⟩,hex⟩:=(exactPadD_exact3347 A P j F N).mp hj
    let T:=A.add N (A.mul (num M 8) j)
    obtain ⟨V,hV,he⟩:=physical_taut_emit3347 A P W T hgW
    let T':=A.add T (nv M 8)
    have hEq:GlobalRawCode M V T'=appendStream3331 (GlobalRawCode M W T) (TautLocal3347 M) T:=by
      funext i c;exact propext (he i c)
    have hgV:GlobalRawGrammar M (GlobalRawCode M V T') T':=by
      rw [hEq];exact taut_append_grammar3347 B HV (fun _=>A.zero) _ _ hgW
    have hh(x:A.α):RawSat3165 A P V T' x↔RawSat3165 A P W T x:=by
      change AllHit3331 (GlobalRawCode M V T') (fun i=>(M).bit i x)↔AllHit3331 (GlobalRawCode M W T) (fun i=>(M).bit i x)
      rw [hEq];exact taut_append_hits3347 B HV (fun _=>A.zero) _ _ _ hgW
    have hSatV:NumericSat A P V↔NumericSat A P W:=by
      constructor
      · intro h
        obtain ⟨x,_,hx⟩:=rawFromActualVal3205 A P V T' (raw_head_len3347 A P V T' hV) h
        exact actualValFromRaw3205 A P W T x (raw_head_len3347 A P W T h0) ((hh x).mp hx) hgW
      · intro h
        obtain ⟨x,_,hx⟩:=rawFromActualVal3205 A P W T (raw_head_len3347 A P W T h0) h
        exact actualValFromRaw3205 A P V T' x (raw_head_len3347 A P V T' hV) ((hh x).mpr hx) hgV
    apply (exactPadD_exact3347 A P _ F N).mpr
    refine ⟨V,?_⟩
    unfold ExactPad3347 PadPacket3347
    rw [(C).mulS,←ATG.PAResearch.L2525.add_assoc A C,←numNV3085 A P]
    refine ⟨⟨hV,hgV,hSatV.trans hSat⟩,?_⟩
    intro i c
    change GlobalRawCode M V T' i c↔RepeatStream3347 A P F N (A.succ j) i c
    rw [hEq,repeat_succ3347 A P]
    unfold appendStream3331
    exact or_congr (hex i c) Iff.rfl
  exact (exactPadD_exact3347 A P k F N).mp (expanded_induction A C exactPadD3347 ρ hb hs k)

-- Any actual native-emitted word with the specified head and token
-- stream has the SAT equivalence, not merely the existential representative.
include P in
theorem exactStream_sat3347(F N k Q:A.α)(hF:@RawHead3331 M F N)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hQ:@RawHead3331 M Q (A.add N (A.mul (num M 8) k)))
    (hQtok:∀j c,GlobalRawCode M Q (A.add N (A.mul (num M 8) k)) j c↔RepeatStream3347 A P F N k j c):
    NumericSat A P Q↔NumericSat A P F:=by
  obtain ⟨W,⟨hW,hgW,hSat⟩,heW⟩:=exactPad_iterate3347 A P F N k hF hg
  let T:=A.add N (A.mul (num M 8) k)
  have he:GlobalRawCode M Q T=GlobalRawCode M W T:=by
    funext j c;exact propext ((hQtok j c).trans (heW j c).symm)
  have hgQ:GlobalRawGrammar M (GlobalRawCode M Q T) T:=by rw [he];exact hgW
  have hh(x:A.α):RawSat3165 A P Q T x↔RawSat3165 A P W T x:=by
    change AllHit3331 (GlobalRawCode M Q T) (fun i=>(M).bit i x)↔AllHit3331 (GlobalRawCode M W T) (fun i=>(M).bit i x)
    rw [he]
  have hs:NumericSat A P Q↔NumericSat A P W:=by
    constructor
    · intro h
      obtain ⟨x,_,hx⟩:=rawFromActualVal3205 A P Q T (raw_head_len3347 A P Q T hQ) h
      exact actualValFromRaw3205 A P W T x (raw_head_len3347 A P W T hW) ((hh x).mp hx) hgW
    · intro h
      obtain ⟨x,_,hx⟩:=rawFromActualVal3205 A P W T (raw_head_len3347 A P W T hW) h
      exact actualValFromRaw3205 A P Q T x (raw_head_len3347 A P Q T hQ) ((hh x).mpr hx) hgQ
  exact hs.trans hSat

#print axioms repeat_zero3347
#print axioms repeat_succ3347
#print axioms repeatD_exact3347
#print axioms exactTokenD_exact3347
#print axioms exactPadD_exact3347
#print axioms exactPad_iterate3347
#print axioms exactStream_sat3347
end ATG.PAResearch.Z3347Repeat
