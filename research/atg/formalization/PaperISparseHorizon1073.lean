import PaperISparseTerminal1073
import GrammarCut
import PaperIHardStandardBound

/-! Genuine code size and retained complete fixed-clock histories for the
sparse finite approximants in the arithmetic-initial polynomial cut. -/
namespace PaperI.SparseHorizon1073
open PaperI.Native PaperI.SparseCounterCode1072 PaperI.SparseEnumeration1072
open PaperI.SparseTerminal1073 PaperI.HardNative
open ATG.PaperII.PCMCounter
open ATG.PaperII.Loader
open ATG.PaperII.FairProducer (iterate iterate_chain)
open ATG.PaperII.PCMCutoff (iter)
open ATG.TwoSorted ATG.CanonicalStrings ATG.NonstandardStrings ATG.NonstandardArithmetic
open ATG.PowerGrammarHorizon ATG.GrammarCut Filter
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def rawCode (s J:Nat):Bits:=
  List.replicate (nativeCode s J).q true ++ false::bodyBits .search (nativeCode s J).q (nativeCode s J).rows

theorem raw_mark (s J:Nat):mark (rawCode s J)=marked s J:=rfl
theorem code_q (s J:Nat):(nativeCode s J).q=q J:=rfl

def coeff (s:Nat):Nat:=if s=1 then 6 else 1
def clock (s n:Nat):Nat:=coeff s*(n+2)^s

theorem clock_large (s n:Nat)(hs:1≤s):n<clock s n∧(6*(n+2)≤clock s n∨(n+2)^2≤clock s n):=by
  by_cases h:s=1
  · subst s
    simp [clock,coeff]
    omega
  · have hp:(n+2)^2≤(n+2)^s:=Nat.pow_le_pow_right (by omega) (by omega)
    have hn:n<(n+2)^2:=by nlinarith
    simp [clock,coeff,h]
    omega

theorem iter_eq (f:Config→Config)(c:Config)(n:Nat):iter f c n=iterate f c n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>change f (iter f c n)=f (iterate f c n);rw [ih]

theorem sparse_native_horizon (s J:Nat)(F:Bits)(hs:1≤s)(hJ:F.length≤2^(J+2)):
    term (rawCode s J) F (clock s F.length) ∧ yes (rawCode s J) F (clock s F.length)=D s F:=by
  have hh:=clock_large s F.length hs
  have hc:=clocked_native s J F (clock s F.length) hJ hh.1 hh.2
  dsimp only at hc
  rw [iter_eq] at hc
  have hp:machine (rawCode s J)=some (nativeCode s J):=by rw [machine,raw_mark,SparseCounterCode1072.marked_valid]
  unfold term yes result
  rw [hp]
  change q J≤_ ∧ decide (_=q J)=D s F
  refine ⟨hc.1,?_⟩
  cases hv:D s F
  · simp [hv] at hc
    simp [hv,hc.2]
  · simp [hv] at hc
    simp [hv,hc.2]

theorem marked_canon (s J:Nat):Canon (marked s J):=by
  right
  simp [←raw_mark,mark]

theorem marked_bound (s J:Nat):(marked s J).length≤q J+2+36*q J*(q J+14):=by
  rw [marked_size]
  have hw:rowWidth .search (q J)≤q J+14:=by
    change (q J+1).log2+1+12≤q J+14
    have hl:=Nat.log2_le_self (q J+1)
    omega
  have hm:=Nat.mul_le_mul_left (36*q J) hw
  omega

theorem code_retained (s:Nat):Poly (Len (ofStrings (fun i=>marked s (depth i)))):=by
  have hj:Poly (ofSeq depth):=⟨2,leM_refl _⟩
  have hq:Poly (ofSeq fun i=>q (depth i)):=poly_add_seq _ _
    (poly_mul_seq (fun _=>2) depth (std_poly 2) hj) (std_poly 36)
  have h1:=poly_add_seq (fun i=>q (depth i)) (fun _=>2) hq (std_poly 2)
  have h2:=poly_mul_seq (fun _=>36) (fun i=>q (depth i)) (std_poly 36) hq
  have h3:=poly_add_seq (fun i=>q (depth i)) (fun _=>14) hq (std_poly 14)
  exact poly_initial (poly_add_seq _ _ h1 (poly_mul_seq _ _ h2 h3))
    ((leM_seq _ _).mpr (Filter.Eventually.of_forall fun i=>marked_bound s (depth i)))

def retainedCode (s:Nat):canonicalCut.Str:=
  ⟨ofStrings (fun i=>marked s (depth i)),
    (canonS_rep _).mpr (Filter.Eventually.of_forall fun i=>marked_canon s (depth i)),
    code_retained s⟩

theorem cofinal_horizon (F:Nat→Bits)(hF:Poly (ofSeq fun i=>(F i).length)):
    ∀ᶠ i in (U:Filter Nat),(F i).length≤2^(depth i+2):=by
  have h:leM (ofSeq fun i=>(F i).length) (ofSeq fun i=>2^(depth i)):=cut_length_below_horizon _ hF
  exact ((leM_seq _ _).mp h).mono fun i hi=>hi.trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem sparse_eventual_correct (s:Nat)(F:Nat→Bits)(hs:1≤s)(hF:Poly (ofSeq fun i=>(F i).length)):
    ∀ᶠ i in (U:Filter Nat),term (rawCode s (depth i)) (F i) (clock s (F i).length)∧
      yes (rawCode s (depth i)) (F i) (clock s (F i).length)=D s (F i):=
  (cofinal_horizon F hF).mono fun i hi=>sparse_native_horizon s (depth i) (F i) hs hi

def history (C:Code)(F:Bits)(T:Nat):Bits:=
  standardPacked C F T (makeChain (step .search (some C) F) (initial .search (some C) T) T)

theorem history_rows (C:Code)(F:Bits)(T:Nat):
    checkRows .search (some C) F T (makeChain (step .search (some C) F) (initial .search (some C) T) T)=true:=
  (checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩

theorem history_check (C:Code)(E F:Bits)(T:Nat)(hp:parseMarked .search E=some C):
    checkPackedTrace .search E (mark F) T (history C F T)=true:=
  checked_packed_roundtrip_valid hp (history_rows C F T)

theorem history_canon (C:Code)(F:Bits)(T:Nat):Canon (history C F T):=
  standardPacked_canonical _ _ _ _

theorem history_size (C:Code)(E F:Bits)(T:Nat)(hp:parseMarked .search E=some C):
    (history C F T).length≤(C.q+2)*(C.q+2)+(T+1)*(C.q+2+(F.length+2)+8*(T+1))+1:=by
  unfold history standardPacked
  rw [packTrace_length (standardPacked_good E F C T _ hp (history_rows C F T))]
  simp only [tapes,outWidth,if_true]
  have he:C.q+2+(F.length+2)+3*2*(T+1)+2*(T+1)=C.q+2+(F.length+2)+8*(T+1):=by omega
  rw [he]
  have hw:width C.q≤C.q+2:=by unfold width;have h:=Nat.log2_le_self (C.q+1);omega
  have h1:=Nat.mul_le_mul_left (C.q+2) hw
  omega

theorem poly_pow_seq (f:Nat→Nat)(h:Poly (ofSeq f))(d:Nat):Poly (ofSeq fun i=>f i^d):=by
  induction d with
  | zero=>simpa using std_poly 1
  | succ d ih=>simpa only [pow_succ] using poly_mul_seq _ _ ih h

theorem clock_retained (s:Nat)(F:Nat→Bits)(h:Poly (ofSeq fun i=>(F i).length)):
    Poly (ofSeq fun i=>clock s (F i).length):=
  poly_mul_seq (fun _=>coeff s) _ (std_poly _) (poly_pow_seq _ (poly_add_seq _ _ h (std_poly 2)) s)

theorem history_retained (C:Nat→Code)(E F:Nat→Bits)(T:Nat→Nat)
    (hp:∀ i,parseMarked .search (E i)=some (C i))
    (hq:Poly (ofSeq fun i=>(C i).q))
    (hn:Poly (ofSeq fun i=>(F i).length))(ht:Poly (ofSeq T)):
    Poly (Len (ofStrings fun i=>history (C i) (F i) (T i))) :=by
  have hq2:=poly_add_seq _ _ hq (std_poly 2)
  have hn2:=poly_add_seq _ _ hn (std_poly 2)
  have ht1:=poly_add_seq _ _ ht (std_poly 1)
  have hb:=poly_add_seq _ _ (poly_add_seq _ _ hq2 hn2) (poly_mul_seq (fun _=>8) _ (std_poly 8) ht1)
  have hbound:=poly_add_seq _ _ (poly_add_seq _ _ (poly_mul_seq _ _ hq2 hq2)
    (poly_mul_seq _ _ ht1 hb)) (std_poly 1)
  exact poly_initial hbound ((leM_seq _ _).mpr (Filter.Eventually.of_forall fun i=>history_size (C i) (E i) (F i) (T i) (hp i)))

def retainedHistory (C:Nat→Code)(E F:Nat→Bits)(T:Nat→Nat)
    (hp:∀ i,parseMarked .search (E i)=some (C i))
    (hq:Poly (ofSeq fun i=>(C i).q))
    (hn:Poly (ofSeq fun i=>(F i).length))(ht:Poly (ofSeq T)):canonicalCut.Str:=
  ⟨ofStrings (fun i=>history (C i) (F i) (T i)),
    (canonS_rep _).mpr (Filter.Eventually.of_forall fun i=>history_canon (C i) (F i) (T i)),
    history_retained C E F T hp hq hn ht⟩

theorem sparse_history_retained (s:Nat)(F:Nat→Bits)(hF:Poly (ofSeq fun i=>(F i).length)):
    Poly (Len (ofStrings fun i=>history (nativeCode s (depth i)) (F i) (clock s (F i).length))) :=by
  apply history_retained _ (fun i=>marked s (depth i)) _ _ (fun i=>marked_valid s (depth i)) _ hF (clock_retained s F hF)
  rw [show (fun i=>(nativeCode s (depth i)).q)=(fun i=>q (depth i)) from rfl]
  exact poly_add_seq _ _ (poly_mul_seq (fun _=>2) depth (std_poly 2) (⟨2,leM_refl _⟩:Poly (ofSeq depth))) (std_poly 36)

#print axioms raw_mark
#print axioms code_q
#print axioms clock_large
#print axioms iter_eq
#print axioms sparse_native_horizon
#print axioms marked_canon
#print axioms marked_bound
#print axioms code_retained
#print axioms cofinal_horizon
#print axioms sparse_eventual_correct
#print axioms history_rows
#print axioms history_check
#print axioms history_canon
#print axioms history_size
#print axioms poly_pow_seq
#print axioms clock_retained
#print axioms history_retained
#print axioms sparse_history_retained
end
end PaperI.SparseHorizon1073
