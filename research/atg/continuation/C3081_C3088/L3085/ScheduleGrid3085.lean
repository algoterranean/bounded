import LiteralGrid3077
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open Arithmetic (feval)
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

-- A literal arithmetic source schedule selects physical input head,
-- finite state and work head; fixed linked assignment has cursor zero.
-- The graph may be any literal formula, with internal row index and
-- arbitrary parameters, not merely a standard finite set of rows.
def schedEnv3085(n x B QB HB stride rank:A.α)(ρ:A.Env):A.Env:=
  Arithmetic.push n (Arithmetic.push x (Arithmetic.push B (Arithmetic.push QB
    (Arithmetic.push HB (Arithmetic.push stride (Arithmetic.push rank ρ))))))
def schedMap3085:TS
  | 0=>.var 0
  | 1=>.var 1
  | 2=>.var 2
  | 3=>.var 4
  | j+4=>.var (j+12)
def schedCtrlMap3085:TS
  | 0=>.var 3
  | 1=>.var 0
  | 2=>.var 5
  | 3=>.var 6
  | 4=>.var 7
  | 5=>.var 8
  | 6=>.var 9
  | 7=>.var 10
  | 8=>.var 2
  | _=>.var 1
def schedTapeMap3085:TS
  | 0=>.var 3
  | 1=>.zero
  | 2=>.var 5
  | 3=>.var 6
  | 4=>.var 7
  | _=>.var 1
def scheduleD3085(f:DFormula):DFormula:=
  .ex (.ex (.ex (dand (substF schedMap3085 f)
     (dor (substF schedCtrlMap3085 freeControlD3013) (substF schedTapeMap3085 tapeLocalD2965)))))
def scheduleAt3085(f:DFormula)(ρ:A.Env)(k h s p:A.α):Prop:=
  feval E (Arithmetic.push p (Arithmetic.push s (Arithmetic.push h (Arithmetic.push k ρ)))) f
def scheduleRank3085:DFormula:=bitD (.var 8) (.var 0)

include P in
theorem scheduleEval3085(f:DFormula)(ρ:A.Env)(n x B QB HB stride rank k off:A.α):
    feval E (Arithmetic.push off (Arithmetic.push k (schedEnv3085 A n x B QB HB stride rank ρ))) (scheduleD3085 f)↔
      ∃h s p,scheduleAt3085 A P f ρ k h s p∧frameSpec3021 A P n x B QB HB stride h s p A.zero off:=by
  unfold scheduleD3085
  change (∃h s p,feval E _ (dand _ _))↔_
  apply exists_congr;intro h;apply exists_congr;intro s;apply exists_congr;intro p
  let ξ:=Arithmetic.push p (Arithmetic.push s (Arithmetic.push h (Arithmetic.push off (Arithmetic.push k (schedEnv3085 A n x B QB HB stride rank ρ)))))
  have hm:Arithmetic.envT E ξ schedMap3085=Arithmetic.push p (Arithmetic.push s (Arithmetic.push h (Arithmetic.push k ρ))):=by
    funext i;rcases i with _|_|_|_|_|i <;> rfl
  have hc:Arithmetic.envT E ξ schedCtrlMap3085=Arithmetic.push off (Arithmetic.push p (carryParams2965 A n x B (controlsEnv2973 A QB HB stride h s))):=by
    funext i;rcases i with _|_|_|_|_|_|_|_|_|i <;> rfl
  have ht:Arithmetic.envT E ξ schedTapeMap3085=Arithmetic.push off (Arithmetic.push A.zero (carryParams2965 A n x B (fun _=>s))):=by
    funext i;rcases i with _|_|_|_|_|i <;> rfl
  change feval E ξ (dand _ _)↔_
  rw [Arithmetic.dand_eval,Arithmetic.dor_eval,Arithmetic.substF_eval,Arithmetic.substF_eval,Arithmetic.substF_eval,hm,hc,ht]
  exact and_congr Iff.rfl (or_congr (freeControlExact3013 A P n x B QB HB stride h s p off)
    (tapeLocalExact2965 A P n x B A.zero off (fun _=>s)))

include P in
theorem scheduleRankExact3085(a start n x B QB HB stride rank:A.α)(ρ:A.Env):
    feval E (Arithmetic.push a (Arithmetic.push start (schedEnv3085 A n x B QB HB stride rank ρ))) scheduleRank3085↔(M).bit a rank:=by
  unfold scheduleRank3085
  rw [bitD_internal E H Q]
  rfl

-- One actual marked history for any uniquely specified internal row
-- schedule. Uniqueness needed only for selected rows. No induction
-- over external segment lists or arbitrary set comprehension.
include P in
theorem scheduleGrid3085(n T x start:A.α)(f:DFormula)(ρ:A.Env):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))∧
      ∀k h s p,leP A (A.add start k) T→scheduleAt3085 A P f ρ k h s p→
        (∀h' s' p',scheduleAt3085 A P f ρ k h' s' p'→h'=h∧s'=s∧p'=p)→
        RowFrame3021 A P q b n T x W (A.add start k) h s p A.zero:=by
  let rank:=embedWord2973 A nativeRankMarked2981
  let B:=cellBase2965 A P q n T
  let QB:=qSize2973 A P q
  let HB:=headBase2973 A P q n
  let ξ:=schedEnv3085 A n x B QB HB (A.succ T) rank ρ
  obtain ⟨W,hlen,hh,hr⟩:=shiftedGrid2989 A P (scheduleD3085 f) scheduleRank3085
    (rankSize2965 A P q b) (A.succ T) (width2965 A P q n T) start ξ
  have hR:rankSize2965 A P q b=num M 476:=rankAreaI2997 A P
  have hlen':leP A (num M 476) ((M).length W):=by
    rw [hlen,←hR]
    exact le_trans A C _ _ _ (add_ge_left A _ _) (lt_le A _ _ (lt_self_succ A C _))
  have hbit:∀j:Nat,j<476→((M).bit (num M j) W↔nativeRankMarked2981.getD j false=true):=by
    intro j hj
    have hj':ltP A (num M j) (rankSize2965 A P q b):=by
      rw [hR,show num M 476=A.succ (num M 475) from numSucc2973 A P 475]
      exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
    rw [hh _ hj',scheduleRankExact3085 A P]
    exact embedWordBit2973 A P _ _
  refine ⟨W,staticInPackedW2989 A P W hlen' hbit,hbit,?_⟩
  intro k h s p hb hs hu off hoff
  rw [hr k off ((lt_succ_le A C _ _).mpr hb) hoff,
    scheduleEval3085 A P f ρ n x B QB HB (A.succ T) rank k off]
  constructor
  · rintro ⟨h',s',p',hg,hf⟩
    obtain ⟨rfl,rfl,rfl⟩:=hu h' s' p' hg
    exact hf
  · exact fun hf=>⟨h,s,p,hs,hf⟩

#print axioms scheduleEval3085
#print axioms scheduleRankExact3085
#print axioms scheduleGrid3085
end ATG.PAResearch.L2781
