import DelimRun3125
import LiteralDynamics3085
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L3093
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
open PaperI.PrefixTokens PaperI.PrefixReverse ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "three" => num M 3
local notation "s3" => fun z=>sc M (sc M (sc M z))
local notation "τ" => parserTime3093 A P

include P in
theorem litRelativeFrame3133(F N x u v T origin W start L i a pol row p s h:A.α)(sat pos val:Bool)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol)
    (hs:sat=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x i)
    (hp:pol=(if pos then oneA A else A.zero))(hv:val=true↔(M).bit a x)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W)
    (hroom:leP A (A.add origin (τ u v (literalNext3109 A start i a))) T)
    (g:literalPhaseRel3101 A P p s h row (τ u v (A.add start i)) (A.mul three (A.add start i)) a
      (num M (base (clauseMode3077 sat))) (num M (base (literalMode3077 sat pos))) (num M (rewindMode3077 (sat || (val==pos))))):
    RowFrame3021 A P q b (A.mul three N) T x W (A.add origin row) h s p A.zero:=by
  obtain ⟨hn,hf⟩:=literalTimeSpan3109 A P F N start L i a pol u v hcount hl
  obtain ⟨_,hb⟩:=literalPhaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ g
  rw [hf] at hb
  have ht:leP A (A.add origin row) T:=le_trans A C _ _ _
    (add_mono_left A C _ _ origin (lt_le A _ _ hb)) hroom
  exact hframe row p s h ht (Or.inl ⟨start,L,i,a,pol,_,hc,hl,rfl,sat,pos,val,hs,hp,hv,g⟩)

-- Exact physical input-head endpoint: consumption is three bits per
-- token, independent of extra rewind time.
include P in
theorem literalHeadEnd3133(start i a:A.α):
    A.succ (A.mul three (literalNext3109 A start i a))=
    A.succ (s3 (A.add (s3 (A.mul three (A.add start i))) (A.mul three (A.succ a)))):=by
  rw [literalNextExact3109 A P,tokenAdvance3085 A P,mul_add A C,tokenAdvance3085 A P]

include P in
theorem literalEndShift3133(F N start L i a pol u v origin:A.α)
    (hc:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol):
    A.add origin (τ u v (literalNext3109 A start i a))=
      A.add (s3 (A.add (s3 (A.add origin (τ u v (A.add start i)))) (A.mul three (A.succ a)))) (A.succ a):=by
  obtain ⟨_,hf⟩:=literalTimeSpan3109 A P F N start L i a pol u v hc hl
  rw [←hf]
  unfold litFinish3109 litR3109 litE3109 litS3109
  simp only [addThree3109 A P,scEq3005 A P,(C).addS,←add_assoc A C]

-- Every phase of the actual literal is extracted from exactly the
-- same global W; only its final shared row is owned by the next token.
include P in
theorem literalPacked3133(F N x u v T origin W start L i a pol:A.α)(sat pos val:Bool)
    (hc:ClauseGrammarI M L (RawWindowCode M (GlobalRawCode M F N) start L))
    (hl:RawLiteralI M (RawWindowCode M (GlobalRawCode M F N) start L) i a pol)
    (hs:sat=true↔ClausePrefixHit3093 A P (RawWindowCode M (GlobalRawCode M F N) start L) x i)
    (hp:pol=(if pos then oneA A else A.zero))(hv:val=true↔(M).bit a x)
    (hcount:SumHist3093 A P strokeCountD3093 (fun _=>F) N u v)
    (hframe:PackedFullFrames3125 A P F N x u v T origin W)
    (hroom:leP A (A.add origin (τ u v (literalNext3109 A start i a))) T):
    LiteralFrames3077 A P (A.mul three N) T x (A.add origin (τ u v (A.add start i)))
      (A.mul three (A.add start i)) a W sat pos val:=by
  let r:=τ u v (A.add start i)
  let j:=A.mul three (A.add start i)
  let S:=A.add r three
  let J:=A.add (A.succ j) three
  let E:=A.add S (A.mul three (A.succ a))
  let H:=A.add J (A.mul three (A.succ a))
  let R:=A.add E three
  let m:=literalMode3077 sat pos
  let c:=clauseMode3077 sat
  have frame(row p s h:A.α)
      (g:literalPhaseRel3101 A P p s h row r j a (num M (base c)) (num M (base m)) (num M (rewindMode3077 (sat || (val==pos))))):
      RowFrame3021 A P q b (A.mul three N) T x W (A.add origin row) h s p A.zero:=
    litRelativeFrame3133 A P F N x u v T origin W start L i a pol row p s h sat pos val hc hl hs hp hv hcount hframe hroom g
  have n1:num M (first c 0)=A.add (num M (base c)) (num M 1):=by unfold first;rw [Nat.add_zero,numAdd2973 A P]
  have n2:num M (second c 1)=A.add (num M (base c)) (num M 4):=by unfold second;rw [←numAdd2973 A P]
  have n3:num M (first m 1)=A.add (num M (base m)) (num M 2):=by unfold first;rw [←numAdd2973 A P]
  have n4:num M (second m 2)=A.add (num M (base m)) (num M 5):=by unfold second;rw [←numAdd2973 A P]
  have hS:A.add origin S=s3 (A.add origin r):=by dsimp [S];rw [addThree3109 A P];simp only [scEq3005 A P,(C).addS]
  have hJ:J=A.succ (s3 j):=by dsimp [J];rw [addThree3109 A P];simp only [scEq3005 A P]
  have hE:A.add origin E=A.add (s3 (A.add origin r)) (A.mul three (A.succ a)):=by dsimp [E];rw [←add_assoc A C,hS]
  have hH:H=A.succ (A.add (s3 j) (A.mul three (A.succ a))):=by dsimp [H];rw [hJ,scEq3005 A P,succ_add A C];simp only [scEq3005 A P]
  have hR:A.add origin R=s3 (A.add (s3 (A.add origin r)) (A.mul three (A.succ a))):=by dsimp [R];rw [←add_assoc A C,hE,addThree3109 A P]
  have hRH:A.add H three=A.succ (s3 (A.add (s3 j) (A.mul three (A.succ a)))):=by rw [hH,addThree3109 A P];simp only [scEq3005 A P]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact frame r _ _ _ (Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩))
  · rw [scEq3005 A P,←(C).addS,n1]
    exact frame (A.succ r) _ _ _ (Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)))
  · rw [scEq3005 A P,scEq3005 A P,←(C).addS,←(C).addS,n2]
    exact frame (A.succ (A.succ r)) _ _ _ (Or.inl (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)))
  · intro k rr hk hrr z hz he
    have hk':leP A k a:=(lt_succ_le A C _ _).mp hk
    have hphase:phaseGraph3101 A k (num M ([base m,first m 1,second m 2].getD z 0))
      (A.add (A.add J (A.mul three k)) rr) (A.add (A.add S (A.mul three k)) rr)
      (A.add S (A.mul three k)) (A.add J (A.mul three k)) (num M (base m)) k (num M 2) (num M 5):=by
      apply (phaseTag3109 A P _ _ _ _ _ _ _ _ _ _).mpr
      refine ⟨z,hz,by rw [he],by rw [he],?_,rfl⟩
      have hz':z=0∨z=1∨z=2:=by omega
      rcases hz' with rfl|rfl|rfl <;> simp [n3,n4]
    have f:=frame _ _ _ _ (Or.inr (Or.inl ⟨k,hk',hphase⟩))
    unfold strokeIndex3069
    rw [←add_assoc A C,←add_assoc A C,hS,hJ] at f
    rw [←add_assoc A C,←add_assoc A C]
    exact f
  · have f:=frame E _ _ _ (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl,rfl,rfl,rfl⟩))))
    change RowFrame3021 A P q b (A.mul three N) T x W (A.add origin E) H _ _ _ at f
    rw [hE,hH] at f;exact f
  · have f:=frame (A.succ E) _ _ _ (Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl⟩)))))
    change RowFrame3021 A P q b (A.mul three N) T x W (A.add origin (A.succ E)) (A.succ H) _ _ _ at f
    rw [(C).addS,hE,hH,←n3] at f
    simpa only [scEq3005 A P] using f
  · have f:=frame (A.succ (A.succ E)) _ _ _ (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl⟩)))))
    change RowFrame3021 A P q b (A.mul three N) T x W (A.add origin (A.succ (A.succ E))) (A.succ (A.succ H)) _ _ _ at f
    rw [(C).addS,(C).addS,hE,hH,←n4] at f
    simpa only [scEq3005 A P] using f
  · intro k p hk
    have f:=frame (A.add R k) p (num M (rewindMode3077 (sat || (val==pos)))) (A.add H three)
      (Or.inr (Or.inr (Or.inr ⟨k,hk,rfl,rfl,rfl⟩)))
    rw [←add_assoc A C,hR,hRH] at f
    exact f
  · have f:=hframe _ _ _ _ hroom (afterLiteralOwner3125 A P F N x u v start L i a pol sat pos val hc hl hs hp hv)
    rw [literalEndShift3133 A P F N start L i a pol u v origin hcount hl,literalHeadEnd3133 A P] at f
    exact f

#print axioms litRelativeFrame3133
#print axioms literalHeadEnd3133
#print axioms literalEndShift3133
#print axioms literalPacked3133
end ATG.PAResearch.L2781
