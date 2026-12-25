import PaperIVNativeFullOracle1092
import PaperIVCompilerTemplate1092
import PaperIVCompilerInitActual1092
namespace ATG.PaperIVActualCompiler1092
open ATG.PaperIVClockTokens1092 ATG.PaperIVCompilerBudget1092 ATG.PaperIVCompiler1090
open ATG.PaperIVNativeCounting1088 ATG.PaperIVNativeTableauCount1088
open ATG.PaperIVNativeCoordinate1089 ATG.PaperIVNativeOracleBridge1091
open ATG.PaperIVNativeSource1092 ATG.PaperIVNativeFullOracle1092
open ATG.PaperIVFullOracleProtocol1091 ATG.PaperIVSourceRequests1091 ATG.PaperIVReplyCollect1091
open ATG.PaperIVVerifier1088 ATG.PaperIVExprProgram1089
open ATG.PaperIVOracleBudget1091 ATG.PaperIVRawCNF1090 ATG.PaperIVCoordinate1087
open ATG.PaperIVCRTBitFold1089 ATG.BinaryPVCut PNP.Complexity.Polynomial PNP.TM

def fullRawActual {n : Nat} (tm : TM n) (x : List Bool) (d t : Nat) : SingleRun :=
  let a := initTemplateActual tm x d t
  let b := stepTemplateActual (B:=verifierB x d t) tm
  let fs := fields n (verifierB x d t)
  let c := repeatRaw (u d) (u fs.length) a.result b.result (u t)
  let s := fieldScan (.state ⟨n,by omega⟩) (u (n+verifierB x d t+5)) fs
  let o := lookup s.value c.result.outs
  ⟨⟨c.result.count,c.result.rows,o.value⟩,a.ticks+b.ticks+c.ticks+s.ticks+o.ticks⟩

theorem fullRawActual_eq {n : Nat} (tm : TM n) (x : List Bool) (d t : Nat) :
    (fullRawActual tm x d t).result=(fullRaw tm x d t).result ∧
    (fullRawActual tm x d t).ticks≤(fullRaw tm x d t).ticks+(stepTemplateActual (B:=verifierB x d t) tm).ticks+(initTemplateActual tm x d t).ticks := by
  simp only [fullRawActual,fullRaw,stepTemplateActual_exact,stepTemplate_exact,initTemplateActual_exact,initTemplate_exact]
  constructor
  · trivial
  · omega

def stepExtra (V : ClockVerifier) (L : Nat) :=
  let n := V.states
  let b := B V L
  let f := F V L
  let m := N V L
  1+f*(1+(4*n+1)*20*(n+b+6)+(12+40*n)*(2+f*(n+b+6))+1)+
    (1+(f*(12+40*n))*(200*(m+1)^3)+f*(100*(m+1)^3+1))+
    100*(n+b+4)^2+20*(n+1)^2

theorem stepExtra_poly (V : ClockVerifier) : PolyDom (stepExtra V) := by
  unfold stepExtra
  exact polyDom_add (polyDom_add (polyDom_add
    (polyDom_add (polyDom_const 1) (polyDom_mul (F_poly V) (polyDom_add
        (polyDom_add (polyDom_add (polyDom_const 1)
          (polyDom_mul (polyDom_const ((4*V.states+1)*20))
            (polyDom_add (polyDom_add (polyDom_const V.states) (B_poly V)) (polyDom_const 6))))
          (polyDom_mul (polyDom_const (12+40*V.states)) (polyDom_add (polyDom_const 2)
            (polyDom_mul (F_poly V) (polyDom_add (polyDom_add (polyDom_const V.states) (B_poly V)) (polyDom_const 6))))))
        (polyDom_const 1))))
    (polyDom_add (polyDom_add (polyDom_const 1) (polyDom_mul
      (polyDom_mul (F_poly V) (polyDom_const (12+40*V.states)))
      (polyDom_mul (polyDom_const 200) (polyDom_pow _ (polyDom_add (N_poly V) (polyDom_const 1)) 3))))
      (polyDom_mul (F_poly V) (polyDom_add (polyDom_mul (polyDom_const 100)
        (polyDom_pow _ (polyDom_add (N_poly V) (polyDom_const 1)) 3)) (polyDom_const 1)))))
    (polyDom_mul (polyDom_const 100) (polyDom_pow _ (polyDom_add
      (polyDom_add (polyDom_const V.states) (B_poly V)) (polyDom_const 4)) 2)))
    (polyDom_const (20*(V.states+1)^2))

theorem stepActual_bound (V : ClockVerifier) (x : List Bool) :
    (stepTemplateActual (B:=verifierB x (width V x) (clockBudget V x)) V.tm).ticks≤stepExtra V x.length := by
  let b:=verifierB x (width V x) (clockBudget V x)
  let f:=(fields V.states b).length
  let m:=compilerBound V.tm x (width V x) (clockBudget V x)
  have hm:m=width V x+f+8*f+(clockBudget V x+1)*(4*f*(12+40*V.states)):=rfl
  have hF:f≤m:=by rw [hm]; omega
  have hs:4*(f*(12+40*V.states))≤m:=by rw [hm,Nat.add_mul,Nat.one_mul,←Nat.mul_assoc]; omega
  have h:=stepTemplateActual_cost (B:=b) V.tm m hF hs
  have hf:f=F V x.length:=by dsimp [f,b];rw [fields_length];rfl
  have hn:m=N V x.length:=by dsimp [m];unfold compilerBound N;change width V x+f+8*f+(clockBudget V x+1)*(4*f*(12+40*V.states))=_;rw [hf];rfl
  change (stepTemplateActual (B:=b) V.tm).ticks≤_
  simpa only [stepExtra,←hf,←hn,B,D,T,inputClockArg,clockBudget,width,verifierB,b] using h


def initExtra (V : ClockVerifier) (L : Nat) :=
  initBudget V.states L (D V L) (F V L) (N V L)+100*(V.states+B V L+4)^2

theorem initExtra_poly (V : ClockVerifier) : PolyDom (initExtra V) := by
  unfold initExtra initBudget
  exact (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_const 1) (polyDom_mul (F_poly V) (polyDom_add (polyDom_add (polyDom_add (polyDom_mul (polyDom_const 2) (polyDom_const V.states)) (polyDom_mul (polyDom_const 2) polyDom_id)) (D_poly V)) (polyDom_const 8)))) (polyDom_add (polyDom_add (polyDom_const 1) (polyDom_mul (polyDom_mul (polyDom_const 2) (F_poly V)) (polyDom_mul (polyDom_const 200) (polyDom_pow _ (polyDom_add (N_poly V) (polyDom_const 1)) 3)))) (polyDom_mul (F_poly V) (polyDom_add (polyDom_mul (polyDom_const 100) (polyDom_pow _ (polyDom_add (N_poly V) (polyDom_const 1)) 3)) (polyDom_const 1))))) (polyDom_mul (polyDom_const 2) polyDom_id)) (polyDom_const 3)) (polyDom_mul (polyDom_const 100) (polyDom_pow _ (polyDom_add (polyDom_add (polyDom_const V.states) (B_poly V)) (polyDom_const 4)) 2)))

theorem initActual_bound (V : ClockVerifier) (x : List Bool) :
    (initTemplateActual V.tm x (width V x) (clockBudget V x)).ticks≤ initExtra V x.length := by
  let b:=verifierB x (width V x) (clockBudget V x)
  let f:=(fields V.states b).length
  let m:=compilerBound V.tm x (width V x) (clockBudget V x)
  have hm:m=width V x+f+8*f+(clockBudget V x+1)*(4*f*(12+40*V.states)):=rfl
  have hD:width V x≤m:=by rw [hm]; omega
  have hF:8*f≤m:=by rw [hm]; omega
  have h:=initTemplateActual_cost V.tm x (width V x) (clockBudget V x) m hD hF
  have hf:f=F V x.length:=by dsimp [f,b];rw [fields_length];rfl
  have hn:m=N V x.length:=by dsimp [m];unfold compilerBound N;change width V x+f+8*f+(clockBudget V x+1)*(4*f*(12+40*V.states))=_;rw [hf];rfl
  simpa only [initExtra,initBudget,←hf,←hn,B,D,T,inputClockArg,clockBudget,width,verifierB,b] using h

def actualCNFRun (V : ClockVerifier) (x : List Bool) : PackRun :=
  let c := clockTokens V x
  let r := fullRawActual V.tm x c.w.length c.t.length
  let s := emitSource c.w r.result
  ⟨s.bits,c.ticks+r.ticks+s.ticks⟩

theorem actualCNFRun_exact (V : ClockVerifier) (x : List Bool) :
    (actualCNFRun V x).bits=nativeSource V x ∧
    (actualCNFRun V x).ticks≤nativeCNFBudget V x.length+stepExtra V x.length+initExtra V x.length := by
  have hc:=clockTokens_exact V x
  have hd:(clockTokens V x).w.length=width V x:=by rw [hc.1];simp [u,width]
  have ht:(clockTokens V x).t.length=clockBudget V x:=by rw [hc.2.1];simp [u]
  have he:=fullRawActual_eq V.tm x (width V x) (clockBudget V x)
  have h:=nativeCNFRun_exact V x
  have hs:=stepActual_bound V x
  have hi:=initActual_bound V x
  simp only [nativeCNFRun,hd,ht] at h
  simp only [actualCNFRun,hd,ht,he.1]
  refine ⟨h.1,?_⟩
  omega

theorem actualCNFRun_polynomial (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial,∀ x,
      (actualCNFRun V x).bits=nativeSource V x ∧
      (actualCNFRun V x).ticks≤eval p x.length := by
  obtain ⟨p,hp⟩:=polyDom_add (polyDom_add (nativeCNFBudget_poly V) (stepExtra_poly V)) (initExtra_poly V)
  exact ⟨p,fun x=>⟨(actualCNFRun_exact V x).1,(actualCNFRun_exact V x).2.trans (hp x.length)⟩⟩

def actualNativeOracle (V : ClockVerifier) (x : List Bool) (O : List Bool→List Unit) : CRTState :=
  let c:=actualCNFRun V x
  let r:=fullProtocol c.bits O
  ⟨r.modulus,r.answer,c.ticks+r.ticks⟩

theorem actualNativeOracle_polynomial (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial,∀ x O,
      (∀ s∈(sourceRequests (actualCNFRun V x).bits).requests,answerOK O s) →
      decodeBits (actualNativeOracle V x O).answer=nativeCount V x ∧
      (actualNativeOracle V x O).ticks≤eval p x.length := by
  obtain ⟨p,hp⟩:=actualCNFRun_polynomial V
  obtain ⟨q,hq⟩:=native_protocol_correct V
  refine ⟨add p q,?_⟩
  intro x O h
  obtain ⟨he,ht⟩:=hp x
  rw [he] at h
  obtain ⟨ho,hb⟩:=hq x O h
  simp only [actualNativeOracle,he,eval_add]
  exact ⟨ho,Nat.add_le_add ht hb⟩


/-- The compiler with explicitly generated initialization and transition
templates emits the exact geometric query for each native verifier. -/
def actualNativeQuery (V : ClockVerifier) (x : List Bool) : PackRun :=
  let c:=actualCNFRun V x
  ⟨rawReduction c.bits,c.ticks+rawReductionTicks c.bits⟩

theorem actualNativeQuery_exact (V : ClockVerifier) (x : List Bool) (d : Nat) (hd : 2≤d) :
    (actualNativeQuery V x).bits=nativeQuery V x ∧
      acceptedCount d (actualNativeQuery V x).bits=nativeCount V x := by
  have he : (actualNativeQuery V x).bits=nativeQuery V x := by
    simp only [actualNativeQuery,(actualCNFRun_exact V x).1,(rawReduction_polynomial _).1]
    rfl
  exact ⟨he,he ▸ native_query_count V x d hd⟩

theorem actualNativeQuery_polynomial (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial,∀ x,
      (actualNativeQuery V x).ticks≤eval p x.length := by
  obtain ⟨p,hp⟩ := actualCNFRun_polynomial V
  obtain ⟨q,hq⟩ := nativeSourceBudget_poly V
  obtain ⟨r,hr⟩ := polyDom_mul (polyDom_const 600) (polyDom_pow _ (polyDom_add (polyDom_eval q) (polyDom_const 1)) 4)
  refine ⟨add p r,fun x=>?_⟩
  have h := (rawReduction_polynomial (actualCNFRun V x).bits).2
  have hl := native_source_size_bound V x
  rw [←(hp x).1] at hl
  have hlen:=hl.trans (hq x.length)
  have hm : 600*((actualCNFRun V x).bits.length+1)^4 ≤ 600*(eval q x.length+1)^4 := by gcongr
  rw [eval_add]
  exact Nat.add_le_add (hp x).2 (h.trans (hm.trans (hr x.length)))

#print axioms actualNativeQuery_exact
#print axioms actualNativeQuery_polynomial
#print axioms fullRawActual_eq
#print axioms stepExtra_poly
#print axioms stepActual_bound
#print axioms initExtra_poly
#print axioms initActual_bound
#print axioms actualCNFRun_exact
#print axioms actualCNFRun_polynomial
#print axioms actualNativeOracle_polynomial
end ATG.PaperIVActualCompiler1092
