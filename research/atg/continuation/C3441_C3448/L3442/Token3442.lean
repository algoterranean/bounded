import VerifyLeft3426
namespace ATG.PAResearch.L3442
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3346 ATG.PAResearch.L3394 ATG.PAResearch.L3410 ATG.PAResearch.L3426
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 5000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "J" => num M 2

-- Actual token transition with arbitrary three physical symbols and
-- third step may leave input stationary (rejected clause) or advance.
def StdToken3442(raw:List Bool)(q b s0 s1 s2 s3 a0 a1 a2 tr mv im:Nat):Prop:=
  StdVerifyRow3410 raw q b s0 a0 tr s1 tr 1 2∧
  StdVerifyRow3410 raw q b s1 a1 tr s2 tr 1 2∧
  StdVerifyRow3410 raw q b s2 a2 tr s3 tr mv im

theorem scLt3442(x:A.α):ltP A x (sc M x):=by rw [scEq3005 A P];exact lt_self_succ A C _
theorem scLe3442(x:A.α):leP A x (sc M x):=lt_le A _ _ (scLt3442 A P x)
theorem inputRight3442(n ip:A.α)(h:ltP A ip (sc M n)):
    inputMoveI M ip (sc M ip) (num M 2) (sc M n):=
  Or.inr (Or.inr ⟨rfl,Or.inr ⟨(strictPA3085 A P _ _).mpr h,rfl⟩⟩)

include P in
theorem tokenThree3442(raw:List Bool)(q b s0 s1 s2 s3 a0 a1 a2 tr mv im:Nat)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hs3:s3≤q+1)
    (n T origin i ip ip' h h' W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A (sc M (sc M i)) T)(ho:leP A h T)
    (hp:ltP A (sc M (sc M ip)) (sc M n))
    (ha0:inputSymbolI M n ip (num M a0) F)
    (ha1:inputSymbolI M n (sc M ip) (num M a1) F)
    (ha2:inputSymbolI M n (sc M (sc M ip)) (num M a2) F)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J h) (num M tr))
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s0) ip h)
    (hTable:StdToken3442 raw q b s0 s1 s2 s3 a0 a1 a2 tr mv im)
    (hMove:moveI M h h' (num M mv))(hIM:inputMoveI M (sc M (sc M ip)) ip' (num M im) (sc M n)):
    EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (sc M (sc M i))) W (num M s3) ip' h':=by
  have hp1:ltP A (sc M ip) (sc M n):=lt_trans A C _ _ _ (scLt3442 A P _) hp
  have hp0:ltP A ip (sc M n):=lt_trans A C _ _ _ (scLt3442 A P _) hp1
  have hi1:ltP A (sc M i) T:=lt_trans A C _ _ _ (scLt3442 A P _) hi
  have hi0:ltP A i T:=lt_trans A C _ _ _ (scLt3442 A P _) hi1
  have hmStay:moveI M h h (num M 1):=Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)
  have h1:=echoStep3426 A P raw q b s0 a0 tr s1 1 2 hs0 (by omega) n T origin i ip (sc M ip) h h W F hTrace hi0 ho (lt_le A _ _ hp0) ha0 hRead hFrame hTable.1 hmStay (inputRight3442 A P n ip hp0)
  have h2:=echoStep3426 A P raw q b s1 a1 tr s2 1 2 hs1 (by omega) n T origin (sc M i) (sc M ip) (sc M (sc M ip)) h h W F hTrace hi1 ho (lt_le A _ _ hp1) ha1 hRead h1 hTable.2.1 hmStay (inputRight3442 A P n _ hp1)
  exact echoStep3426 A P raw q b s2 a2 tr s3 mv im hs2 hs3 n T origin (sc M (sc M i)) (sc M (sc M ip)) ip' h h' W F hTrace hi ho (lt_le A _ _ hp) ha2 hRead h2 hTable.2.2 hMove hIM

-- Three physical positions of raw token, body symbols and actual bits.
def RawToken3442(n F p:A.α)(a0 a1 a2:Nat):Prop:=
  ltP A (sc M (sc M p)) (sc M n)∧
  inputSymbolI M n p (num M a0) F∧
  inputSymbolI M n (sc M p) (num M a1) F∧
  inputSymbolI M n (sc M (sc M p)) (num M a2) F

-- Actual outside→inside opening token 000 and hit/cap/seen state
-- determined by exact historical finite row certificate.
include P in
theorem openingToken3442(raw:List Bool)(q b s0 s1 s2 s3:Nat)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hs3:s3≤q+1)
    (n T origin i ip W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A (sc M (sc M i)) T)(hRaw:RawToken3442 A P n F ip 1 1 1)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J A.zero) (num M 2))
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s0) ip A.zero)
    (hTable:StdToken3442 raw q b s0 s1 s2 s3 1 1 1 2 1 2):
    EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (sc M (sc M i))) W (num M s3) (sc M (sc M (sc M ip))) A.zero:=by
  obtain ⟨hp,h0,h1,h2⟩:=hRaw
  exact tokenThree3442 A P raw q b s0 s1 s2 s3 1 1 1 2 1 2 hs0 hs1 hs2 hs3
    n T origin i ip (sc M (sc M (sc M ip))) A.zero A.zero W F hTrace hi (zero_le A C _) hp h0 h1 h2 hRead hFrame hTable
    (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (inputRight3442 A P n _ hp)

-- Actual inside closing token 001. Hit true follows outside state;
-- hit false follows fallback carry, leaving the clause last bit under
-- input head and candidate head1. Both real row families, not abstract NO.
include P in
theorem closingToken3442(raw:List Bool)(q b s0 s1 s2 sYes sFail:Nat)(hit:Bool)
    (hs0:s0<q)(hs1:s1<q)(hs2:s2<q)(hsYes:sYes≤q+1)(hsFail:sFail≤q+1)
    (n T origin i ip W F:A.α)
    (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
    (hi:ltP A (sc M (sc M i)) T)(hRaw:RawToken3442 A P n F ip 1 1 2)
    (hRead:pairAtI M W (cellAtI M (num M q) (num M b) n T origin J A.zero) (num M 2))
    (hFrame:EchoFrame3426 A P (num M q) (num M b) n T origin i W (num M s0) ip A.zero)
    (hTable:StdToken3442 raw q b s0 s1 s2 (if hit then sYes else sFail) 1 1 2 2 (if hit then 1 else 2) (if hit then 2 else 1)):
    EchoFrame3426 A P (num M q) (num M b) n T origin (sc M (sc M (sc M i))) W
      (num M (if hit then sYes else sFail)) (if hit then sc M (sc M (sc M ip)) else sc M (sc M ip))
      (if hit then A.zero else (M).one):=by
  obtain ⟨hp,h0,h1,h2⟩:=hRaw
  cases hit
  · exact tokenThree3442 A P raw q b s0 s1 s2 sFail 1 1 2 2 2 1 hs0 hs1 hs2 hsFail
      n T origin i ip (sc M (sc M ip)) A.zero (M).one W F hTrace hi (zero_le A C _) hp h0 h1 h2 hRead hFrame hTable
      (Or.inr (Or.inr ⟨rfl,(zero_add A C _).symm⟩)) (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩))
  · exact tokenThree3442 A P raw q b s0 s1 s2 sYes 1 1 2 2 1 2 hs0 hs1 hs2 hsYes
      n T origin i ip (sc M (sc M (sc M ip))) A.zero A.zero W F hTrace hi (zero_le A C _) hp h0 h1 h2 hRead hFrame hTable
      (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (inputRight3442 A P n _ hp)

#print axioms scLt3442
#print axioms scLe3442
#print axioms inputRight3442
#print axioms tokenThree3442
#print axioms openingToken3442
#print axioms closingToken3442
end ATG.PAResearch.L3442
