import Emitter3331
import PaperIOrdinaryVerifier
namespace ATG.PAResearch.Z3339
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open PaperI.PrefixVerifier PaperI.ActualDecisionSyntax PaperI.OrdinaryVerifier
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

include P in
theorem head_nonempty3339(V N:A.α)(h:@RawHead3331 M V N)(hn:ltP A A.zero N):
    (M).length V≠oneA A:=by
  intro he
  have hh:=h.1
  rw [actual_suc A P,he] at hh
  have hz:A.mul (nv M 3) N=A.zero:=(C).inj _ _ hh.symm
  have hpos:ltP A A.zero (nv M 3):=by
    rw [numNV3085 A P,numSucc2973 A P 2];exact succ_pos A C _
  obtain ⟨k,rfl⟩:=(zero_or_succ A C N).resolve_left (fun he=>not_lt_zero A C _ (he ▸ hn))
  rw [(C).mulS] at hz
  exact not_lt_zero A C _ (hz ▸ lt_le_trans A C _ _ _ hpos (add_ge_right A C _ _))

include P in
theorem rawCheck_iff_global3339(V a N:A.α)(hV:@RawHead3331 M V N)(hn:ltP A A.zero N):
    Check A P rawCheckD (rawEnv A V a)↔GlobalRawVerifier M V a N:=by
  rw [rawCheck_exact A P,ordinary_eval_nonempty M V a (head_nonempty3339 A P V N hV hn)]
  rw [actualRawVerifierFormula_semI (basic_facts M HV (rawInputs M V a)) HV (rawInputs M V a)]
  constructor
  · rintro ⟨k,hk⟩
    have he:N=k:=token_count_from_lengthI B HV (fun _=>A.zero) V N k hV.1 hk.1
    rwa [he]
  · intro h;exact ⟨N,h⟩

-- Literal actual grammar recognition (not a new grammar).
def validRawD3339:DFormula :=
  checkerGraph rawValidCNFFormula (fun _=>.zero) (fun _=>.var 0)

include P in
theorem validRaw_exact3339(V:A.α):
    Check A P validRawD3339 (fun _=>V)↔RawValidI M V:=by
  unfold Check validRawD3339
  rw [checker_graph_eval A P]
  have hn:Arithmetic.envT E (fun _=>V) (fun _=>.zero)=(fun _=>A.zero):=rfl
  have hs:Arithmetic.envT E (fun _=>V) (fun _=>.var 0)=(fun _=>V):=rfl
  rw [hn,hs]
  have he:Eval M (fun _=>A.zero) (fun _=>V) rawValidCNFFormula↔RawValidI M V:=
    rawValidCNFFormula_semI M HV (fun _=>A.zero) (fun _=>V)
  exact ⟨fun h=>he.mp ((boolRel_one A P _ _ h).mp rfl),fun h=>Or.inl ⟨he.mpr h,rfl⟩⟩

include P in
theorem validRaw_at3339(V N:A.α)(hV:@RawHead3331 M V N):
    Check A P validRawD3339 (fun _=>V)↔GlobalRawGrammar M (GlobalRawCode M V N) N:=by
  rw [validRaw_exact3339 A P]
  unfold RawValidI
  constructor
  · rintro ⟨k,hl,hm,hg⟩
    have he:N=k:=token_count_from_lengthI B HV (fun _=>A.zero) V N k hV.1 hl
    rwa [he]
  · intro hg;exact ⟨N,hV.1,hV.2,hg⟩

#print axioms head_nonempty3339
#print axioms rawCheck_iff_global3339
#print axioms validRaw_exact3339
#print axioms validRaw_at3339
end ATG.PAResearch.Z3339

namespace ATG.PAResearch.Z3339
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open Arithmetic (feval teval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "B" => expanded_beta A C
local notation "I" => expanded_induction A C
local notation "L" => expanded_length_laws A C
local notation "M" => actual_PA_words A P

def headD3339(W N:PATerm):DFormula:=
  dand (lenD W (.succ (.mul (nTerm3101 3) N))) (bitD W (.mul (nTerm3101 3) N))

include P in
theorem headD_exact3339(ρ:A.Env)(W N:PATerm):
    feval E ρ (headD3339 W N)↔@RawHead3331 M (teval E ρ W) (teval E ρ N):=by
  unfold headD3339 RawHead3331
  rw [Arithmetic.dand_eval,lenD_graph E H Q (actualWordGraphs E H B I Q L),bitD_internal E H Q]
  change ((A.succ (A.mul (teval E ρ (nTerm3101 3)) (teval E ρ N))=(M).length (teval E ρ W))∧
    (M).bit (A.mul (teval E ρ (nTerm3101 3)) (teval E ρ N)) (teval E ρ W))↔_
  rw [nTermEval3101 A P,numNV3085 A P,actual_suc A P]
  exact and_congr eq_comm Iff.rfl

def validMap3339(W:PATerm):TS
  | 0=>.succ .zero | _=>W
def validD3339(W:PATerm):DFormula := substF (validMap3339 W) validRawD3339
include P in
theorem validD_exact3339(ρ:A.Env)(W:PATerm):
    feval E ρ (validD3339 W)↔Check A P validRawD3339 (fun _=>teval E ρ W):=by
  unfold validD3339 Check
  rw [Arithmetic.substF_eval]
  have he:Arithmetic.envT E ρ (validMap3339 W)=Arithmetic.push (oneA A) (fun _=>teval E ρ W):=by
    funext i;cases i<;>rfl
  rw [he]
  rfl

def nameMap3339(cap N W:PATerm):TS
  | 0=>cap | 1=>N | _=>W
def maxD3339(cap N W:PATerm):DFormula:=
  substF (nameMap3339 cap N W) (dand nameUpperD3205 nameD3205)

include P in
theorem maxD_exact3339(ρ:A.Env)(cap N W:PATerm):
    feval E ρ (maxD3339 cap N W)↔
    MaxName3331 (GlobalRawCode M (teval E ρ W) (teval E ρ N)) (teval E ρ cap):=by
  unfold maxD3339 MaxName3331
  rw [Arithmetic.substF_eval,Arithmetic.dand_eval]
  have he:Arithmetic.envT E ρ (nameMap3339 cap N W)=nameEnv3205 A (teval E ρ cap) (teval E ρ N) (teval E ρ W):=by
    funext i;rcases i with _|_|i<;>rfl
  rw [he,nameUpperExact3205 A P,nameExact3205 A P]
  rfl

def checkMap3339(W w:PATerm):TS
  | 0=>.succ .zero | 1=>W | _=>w
def checkD3339(W w:PATerm):DFormula:=substF (checkMap3339 W w) rawCheckD

include P in
theorem checkD_exact3339(ρ:A.Env)(W w:PATerm):
    feval E ρ (checkD3339 W w)↔Check A P rawCheckD (rawEnv A (teval E ρ W) (teval E ρ w)):=by
  unfold checkD3339 Check
  rw [Arithmetic.substF_eval]
  have hm:Arithmetic.envT E ρ (checkMap3339 W w)=Arithmetic.push (oneA A) (rawEnv A (teval E ρ W) (teval E ρ w)):=by
    funext i;rcases i with _|_|i<;>rfl
  rw [hm]
  rfl

def Agree3339(a p k:A.α):Prop:=∀i,ltP A i k→((M).bit i a↔(M).bit i p)

def agreeD3339(a p k:PATerm):DFormula:=
  dallBelow k (iff3101 (bitD (liftT a) (.var 0)) (bitD (liftT p) (.var 0)))

include P in
theorem agreeD_exact3339(ρ:A.Env)(a p k:PATerm):
    feval E ρ (agreeD3339 a p k)↔Agree3339 A P (teval E ρ a) (teval E ρ p) (teval E ρ k):=by
  unfold agreeD3339 Agree3339
  rw [Arithmetic.dallBelow_eval E H]
  apply forall_congr';intro i
  apply imp_congr_right
  intro _
  unfold iff3101
  rw [Arithmetic.dand_eval]
  change ((feval E _ (bitD _ _)→feval E _ (bitD _ _))∧(feval E _ (bitD _ _)→feval E _ (bitD _ _)))↔_
  simp only [bitD_internal E H Q,Arithmetic.liftT_eval]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

#print axioms headD_exact3339
#print axioms validD_exact3339
#print axioms maxD_exact3339
#print axioms checkD_exact3339
#print axioms agreeD_exact3339
end ATG.PAResearch.Z3339

namespace ATG.PAResearch.Z3339
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
open Arithmetic (feval teval)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "M" => actual_PA_words A P

def PrefixVal3339(W F p k:A.α):Prop:=
  ∀a,Check A P rawCheckD (rawEnv A W a)↔
       Check A P rawCheckD (rawEnv A F a)∧Agree3339 A P a p k

def prefixValD3339(W F p k:PATerm):DFormula:=
  .all (iff3101 (checkD3339 (liftT W) (.var 0))
    (dand (checkD3339 (liftT F) (.var 0)) (agreeD3339 (.var 0) (liftT p) (liftT k))))

include P in
theorem prefixValD_exact3339(ρ:A.Env)(W F p k:PATerm):
    feval E ρ (prefixValD3339 W F p k)↔
      PrefixVal3339 A P (teval E ρ W) (teval E ρ F) (teval E ρ p) (teval E ρ k):=by
  unfold prefixValD3339 PrefixVal3339
  change (∀a,feval E (Arithmetic.push a ρ) (iff3101 _ _))↔_
  apply forall_congr';intro a
  unfold iff3101
  rw [Arithmetic.dand_eval]
  change ((feval E _ (checkD3339 _ _)→feval E _ (dand _ _))∧
    (feval E _ (dand _ _)→feval E _ (checkD3339 _ _)))↔_
  simp only [Arithmetic.dand_eval,checkD_exact3339 A P,agreeD_exact3339 A P,Arithmetic.liftT_eval]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩

def PrefixPacket3339(F N cap p k T W:A.α):Prop:=
  leP A N T∧leP A T (A.add N (A.mul k (A.add cap (num M 5))))∧
  @RawHead3331 M W T∧GlobalRawGrammar M (GlobalRawCode M W T) T∧
  MaxName3331 (GlobalRawCode M W T) cap∧PrefixVal3339 A P W F p k

-- Free [W,T,k,F,N,cap,p]. Prefix word may be UNSAT; grammar and
-- actual retained maximum name are independent of Val existence.
def packetEnv3339(W T k F N cap p:A.α):A.Env:=
  Arithmetic.push W (Arithmetic.push T (Arithmetic.push k (Arithmetic.push F
    (Arithmetic.push N (Arithmetic.push cap (fun _=>p))))))

def packetD3339:DFormula:=
  dand (dle (.var 4) (.var 1))
    (dand (dle (.var 1) (.add (.var 4) (.mul (.var 2) (.add (.var 5) (nTerm3101 5)))))
    (dand (headD3339 (.var 0) (.var 1))
    (dand (validD3339 (.var 0))
    (dand (maxD3339 (.var 5) (.var 1) (.var 0))
      (prefixValD3339 (.var 0) (.var 3) (.var 6) (.var 2))))))

include P in
theorem packetD_exact3339(W T k F N cap p:A.α):
    feval E (packetEnv3339 A W T k F N cap p) packetD3339↔PrefixPacket3339 A P F N cap p k T W:=by
  unfold packetD3339 PrefixPacket3339
  simp only [Arithmetic.dand_eval,Arithmetic.dle_eval E H,headD_exact3339 A P,
    validD_exact3339 A P,maxD_exact3339 A P,prefixValD_exact3339 A P]
  change (leP A N T∧leP A T (A.add N (A.mul k (A.add cap (teval E _ (nTerm3101 5)))))∧
    @RawHead3331 M W T∧Check A P validRawD3339 (fun _=>W)∧MaxName3331 (GlobalRawCode M W T) cap∧
    PrefixVal3339 A P W F p k)↔_
  simp only [nTermEval3101 A P]
  constructor
  · rintro ⟨hlo,hhi,hhead,hvalid,hmax,hval⟩
    exact ⟨hlo,hhi,hhead,(validRaw_at3339 A P W T hhead).mp hvalid,hmax,hval⟩
  · rintro ⟨hlo,hhi,hhead,hg,hmax,hval⟩
    exact ⟨hlo,hhi,hhead,(validRaw_at3339 A P W T hhead).mpr hg,hmax,hval⟩

-- Free [k,F,N,cap,p,limit]. Bind T,W into packet slots above, and
-- re-map to avoid accidental dependence on the extra induction-limit slot.
def packetMap3339:TS
  | 0=>.var 0 | 1=>.var 1 | 2=>.var 2 | 3=>.var 3 | 4=>.var 4 | 5=>.var 5 | _=>.var 6
def loopD3339:DFormula:=
  .imp (dle (.var 0) (.var 5)) (.ex (.ex (substF packetMap3339 packetD3339)))

def loopEnv3339(k F N cap p lim:A.α):A.Env:=
  Arithmetic.push k (Arithmetic.push F (Arithmetic.push N (Arithmetic.push cap (Arithmetic.push p (fun _=>lim)))))

include P in
theorem loopD_exact3339(k F N cap p lim:A.α):
    feval E (loopEnv3339 A k F N cap p lim) loopD3339↔
      (leP A k lim→∃T W,PrefixPacket3339 A P F N cap p k T W):=by
  unfold loopD3339
  change (feval E _ (dle _ _)→(∃T W,feval E (Arithmetic.push W (Arithmetic.push T (loopEnv3339 A k F N cap p lim))) (substF _ _)))↔_
  rw [Arithmetic.dle_eval E H]
  have hm(T W:A.α):Arithmetic.envT E (Arithmetic.push W (Arithmetic.push T (loopEnv3339 A k F N cap p lim))) packetMap3339=
     packetEnv3339 A W T k F N cap p:=by
    funext i;rcases i with _|_|_|_|_|_|i<;>rfl
  simp only [Arithmetic.substF_eval,hm,packetD_exact3339 A P]
  rfl

#print axioms prefixValD_exact3339
#print axioms packetD_exact3339
#print axioms loopD_exact3339
end ATG.PAResearch.Z3339

namespace ATG.PAResearch.Z3339
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3205
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3331
open ATG.TwoSorted PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixReverse.Z3331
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

include P in
theorem agree_succ3339(a p k:A.α):
    Agree3339 A P a p (A.succ k)↔
      Agree3339 A P a p k∧((M).bit k a↔(M).bit k p):=by
  unfold Agree3339
  constructor
  · intro h
    exact ⟨fun i hi=>h i (lt_trans A C _ _ _ hi (lt_self_succ A C k)),
      h k (lt_self_succ A C k)⟩
  · rintro ⟨h,hk⟩ i hi
    rcases (lt_succ_cases A C i k).mp hi with hlt|he
    · exact h i hlt
    · subst i;exact hk

include P in
theorem prefix_base3339(F N cap p:A.α)(hF:@RawHead3331 M F N)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hm:MaxName3331 (GlobalRawCode M F N) cap):
    PrefixPacket3339 A P F N cap p A.zero N F:=by
  refine ⟨le_refl A C _,?_,hF,hg,hm,?_⟩
  · rw [ATG.PAResearch.L2525.zero_mul A C,(C).add0]
    exact le_refl A C _
  · intro a
    exact ⟨fun ha=>⟨ha,fun i hi=>False.elim (not_lt_zero A C i hi)⟩,fun h=>h.1⟩

include P in
theorem prefix_step3339(F N cap p k T W:A.α)
    (hN:ltP A A.zero N)(hk:leP A k cap)
    (h:PrefixPacket3339 A P F N cap p k T W):
    ∃V,PrefixPacket3339 A P F N cap p (A.succ k) (A.add T (A.add k (nv M 5))) V:=by
  classical
  obtain ⟨hlo,hhi,hW,hg,hmax,hval⟩:=h
  let pol:A.α:=if (M).bit k p then oneA A else A.zero
  have hp:pol=A.zero∨pol=oneA A:=by unfold pol;split <;> simp_all
  have hchoice:(pol=oneA A↔(M).bit k p):=by
    by_cases hb:(M).bit k p
    · simp [pol,hb]
    · simp [pol,hb,oneA]
      exact fun he=>(C).noZero _ he.symm 
  obtain ⟨V,hV,hev⟩:=physical_emit3331 A P W T k pol hg hp
  let T':=A.add T (A.add k (nv M 5))
  have hTl:leP A T T':=add_ge_left A _ _
  have hTl':leP A N T':=le_trans A C _ _ _ hlo hTl
  have hTpos:ltP A A.zero T:=lt_le_trans A C _ _ _ hN hlo
  have hTpos':ltP A A.zero T':=lt_le_trans A C _ _ _ hN hTl'
  have hU:=signedUnitGrammar3331 B HV (fun _=>A.zero) k pol hp
  have hpos:strict M (M).zero (A.add k (nv M 5)):=by
    obtain ⟨_,_,ho,_,_⟩:=hU.2
    simpa [zero_add B HV (fun _=>A.zero)] using (hU.1.1 _ _ ho).2
  have hEq:GlobalRawCode M V T'=appendStream3331 (GlobalRawCode M W T) (SignedUnit3331 M k pol) T:=by
    funext i c; exact propext (hev i c)
  have hg':GlobalRawGrammar M (GlobalRawCode M V T') T':=by
    rw [hEq]
    exact append_grammar3331 B HV (fun _=>A.zero) _ _ _ _ hg hU hpos
  have hmax':MaxName3331 (GlobalRawCode M V T') cap:=by
    rw [hEq]
    exact maxName_append3331 B HV (fun _=>A.zero) _ _ _ _ _ hg hp hmax hk
  have hcap:leP A (A.add k (nv M 5)) (A.add cap (num M 5)):=by
    rw [numNV3085 A P,ATG.PAResearch.L2525.add_comm A C k _,ATG.PAResearch.L2525.add_comm A C cap _]
    exact add_mono_left A C _ _ _ hk
  have hbudget:leP A T' (A.add N (A.mul (A.succ k) (A.add cap (num M 5)))):=by
    have hx:=add_mono_left A C _ _ T hcap
    have hy:=add_mono_left A C _ _ (A.add cap (num M 5)) hhi
    -- combine by ordered addition, preserving exact internal polynomial budget
    have hmid:leP A (A.add T (A.add cap (num M 5)))
        (A.add (A.add N (A.mul k (A.add cap (num M 5)))) (A.add cap (num M 5))):=by
      rw [ATG.PAResearch.L2525.add_comm A C T _,ATG.PAResearch.L2525.add_comm A C (A.add N _) _]
      exact hy
    rw [ATG.PAResearch.L2525.succ_mul A C,←ATG.PAResearch.L2525.add_assoc A C]
    exact le_trans A C _ _ _ hx hmid
  refine ⟨V,hTl',hbudget,hV,hg',hmax',?_⟩
  intro a
  have hr:=raw_append_val3331 B HV (fun _=>A.zero) W V a T k pol cap hW hg hmax hp hk hV hev
  change GlobalRawVerifier M V a T'↔GlobalRawVerifier M W a T∧((M).bit k a↔pol=oneA A) at hr
  rw [rawCheck_iff_global3339 A P V a T' hV hTpos',hr,
    ←rawCheck_iff_global3339 A P W a T hW hTpos,hval a,agree_succ3339 A P]
  constructor
  · rintro ⟨⟨hf,ha⟩,hb⟩
    exact ⟨hf,ha,hb.trans hchoice⟩
  · rintro ⟨hf,ha,hb⟩
    exact ⟨⟨hf,ha⟩,hb.trans hchoice.symm⟩

include P in
theorem prefix_iterate3339(F N cap p k:A.α)
    (hN:ltP A A.zero N)(hF:@RawHead3331 M F N)
    (hg:GlobalRawGrammar M (GlobalRawCode M F N) N)
    (hm:MaxName3331 (GlobalRawCode M F N) cap)
    (hk:leP A k (A.succ cap)):
    ∃T W,PrefixPacket3339 A P F N cap p k T W:=by
  let ρ:A.Env:=Arithmetic.push F (Arithmetic.push N (Arithmetic.push cap (Arithmetic.push p (fun _=>k))))
  have hb:feval E (Arithmetic.push A.zero ρ) loopD3339:=
    (loopD_exact3339 A P A.zero F N cap p k).mpr (fun _=>⟨N,F,prefix_base3339 A P F N cap p hF hg hm⟩)
  have hs(j:A.α)(hj:feval E (Arithmetic.push j ρ) loopD3339):
    feval E (Arithmetic.push (A.succ j) ρ) loopD3339:=by
    apply (loopD_exact3339 A P (A.succ j) F N cap p k).mpr
    intro hle
    have hjk:ltP A j k:=(succ_le_lt A C _ _).mp hle
    obtain ⟨T,W,hW⟩:=(loopD_exact3339 A P j F N cap p k).mp hj (lt_le A _ _ hjk)
    have hcap:leP A j cap:=(lt_succ_le A C _ _).mp (lt_le_trans A C _ _ _ hjk hk)
    obtain ⟨V,hV⟩:=prefix_step3339 A P F N cap p j T W hN hcap hW
    exact ⟨_,V,hV⟩
  exact (loopD_exact3339 A P k F N cap p k).mp
    (expanded_induction A C loopD3339 ρ hb hs k) (le_refl A C _)

#print axioms agree_succ3339
#print axioms prefix_base3339
#print axioms prefix_step3339
#print axioms prefix_iterate3339
end ATG.PAResearch.Z3339
