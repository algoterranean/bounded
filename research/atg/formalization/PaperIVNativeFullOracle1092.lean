import PaperIVNativeSource1092

namespace ATG.PaperIVNativeFullOracle1092
open ATG.PaperIVNativeSource1092 ATG.PaperIVNativeCounting1088
open ATG.PaperIVNativeOracleBridge1091 ATG.PaperIVNativeCoordinate1089
open ATG.PaperIVNativeTableauCount1088 ATG.PaperIVCoordinate1087
open ATG.PaperIVFullOracleProtocol1091 ATG.PaperIVSourceRequests1091
open ATG.PaperIVReplyCollect1091 ATG.PaperIVRequestSchedule1091
open ATG.PaperIVCRTBitFold1089 ATG.BinaryPVCut
open PNP.Complexity.Polynomial

/-- Actual generated CNF from the clocked verifier feeds the geometric oracle
protocol directly. Its calculated cost charges unary clock calculation,
raw layer composition, literal CNF emission, prime and field parameter
search, request/reply encoding and CRT passes. The field oracle itself is
external. This is a bit-pass composition, not a native TM execution proof. -/
def nativeFullOracle (V : ClockVerifier) (x : List Bool) (O : List Bool→List Unit) : CRTState :=
  let c := nativeCNFRun V x
  let r := fullProtocol c.bits O
  ⟨r.modulus,r.answer,c.ticks+r.ticks⟩

def nativeRequests (V : ClockVerifier) (x : List Bool) :=
  (sourceRequests (nativeCNFRun V x).bits).requests

theorem nativeRequests_exact (V : ClockVerifier) (x : List Bool) :
    nativeRequests V x=(sourceRequests (nativeSource V x)).requests := by
  rw [nativeRequests,(nativeCNFRun_exact V x).1]

theorem nativeFullOracle_polynomial (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial,∀ x O,
      (∀ s∈nativeRequests V x,answerOK O s) →
      decodeBits (nativeFullOracle V x O).answer=nativeCount V x ∧
      (nativeFullOracle V x O).ticks≤eval p x.length := by
  obtain ⟨p,hp⟩ := nativeCNFBudget_poly V
  obtain ⟨q,hq⟩ := native_protocol_correct V
  refine ⟨add p q,?_⟩
  intro x O h
  have h' : ∀ s∈(sourceRequests (nativeSource V x)).requests, answerOK O s := by
    rwa [nativeRequests_exact V x] at h
  obtain ⟨he,ht⟩ := hq x O h'
  simp only [nativeFullOracle,(nativeCNFRun_exact V x).1,eval_add]
  exact ⟨he,Nat.add_le_add ((nativeCNFRun_exact V x).2.trans (hp x.length)) ht⟩


open ATG.PaperIVRequestEncode1091 ATG.PaperIVProtocolField1091
open ATG.PaperIVPrimeConstruct1081 ATG.PaperIVFieldCoordinate1080 Polynomial

/-- A query emitted directly by the compiler carries parameters of a
genuine quadratic base and irreducible binomial extension; the requested
coordinate is the original accepting-certificate count modulo the prime. -/
theorem nativeRequest_genuine (V : ClockVerifier) (x : List Bool) (r : EncodedRequest)
    (hr : r∈(nativeRequests V x).filterMap decodeRequest) :
    ∃ q, decode r.query=some q ∧ valid 2 q=true ∧
      ∃ b : ZMod r.p, ∃ y : Pair r.p,
        b=(r.b:ZMod r.p) ∧ y=((r.a:ZMod r.p),(r.c:ZMod r.p)) ∧
        ∃ hp : r.p.Prime, ∃ hb : Irreducible (X^2-C b : (ZMod r.p)[X]),
          letI : Fact r.p.Prime := ⟨hp⟩
          letI : Fact (Irreducible (X^2-C b : (ZMod r.p)[X])) := ⟨hb⟩
          Irreducible (powerBinomial (pairEval b y) q.depth) ∧
          (baseCoordinate b (actualFieldCoordinate 2 q (pairEval b y) (by decide))).val=nativeCount V x%r.p := by
  rw [nativeRequests_exact V x] at hr
  simpa only [native_source_count] using emitted_request_genuine (nativeSource V x) r hr

#print axioms nativeRequest_genuine

#print axioms nativeRequests_exact
#print axioms nativeFullOracle_polynomial
end ATG.PaperIVNativeFullOracle1092
