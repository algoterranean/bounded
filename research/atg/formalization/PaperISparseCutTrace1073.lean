import PaperISparseHorizon1073
import PaperITerminalFormula

/-! Literal bounded checker and actual terminal flags for the retained
fixed-clock history, transferred by genuine bounded Łoś. -/
namespace PaperI.SparseCutTrace1073
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof
open PaperI.TransitionProof PaperI.LiveProof PaperI.HardNative
open PaperI.SparseHorizon1073 PaperI.SparseTerminal1073 PaperI.SparseCounterCode1072
open PaperI.SparseEnumeration1072
open ATG.PaperII.FairProducer (iterate iterate_chain)
open ATG.TwoSorted ATG.CanonicalStrings ATG.NonstandardStrings ATG.NonstandardArithmetic
open ATG.PowerGrammarHorizon ATG.GrammarCut Filter
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

def flag (v:Bool):Formula:=(bit (dynState .search dynT (if v then dynQ else succ dynQ)) 1) 0
def terminal:Formula:=.or (flag true) (flag false)

theorem flag_eval {q b n T:Nat}{E F W:Bits}(v:Bool):
    Eval listModel (dynamicEnv q b n T) (traceStrings E W F) (flag v) ↔
      bitAt W (rowBaseN .search q b n T T+(if v then q else q+1)):=by
  cases v <;> simp [flag,bit,Eval,evalTerm,listModel,traceStrings,dynState,dynBase,dynRankSize,
    dynRowSize,dynOutBase,dynCellBase,dynHeadBase,dynQ,dynB,dynN,dynT,dynK,dynamicEnv,
    free,add,mul,zero,one,succ,numeral,eval_natTerm_expanded,rowBaseN,bitAt]

theorem history_flag_exact (C:Code)(E F:Bits)(T:Nat)(hp:parseMarked .search E=some C)(v:Bool):
    Eval listModel (dynamicEnv C.q (width C.q) F.length T)
      (traceStrings E (history C F T) (mark F)) (flag v)↔
      (iterate (step .search (some C) F) (initial .search (some C) T) T).state=(if v then C.q else C.q+1):=by
  let cs:=makeChain (step .search (some C) F) (initial .search (some C) T) T
  let c:=cs.getD T (initial .search (some C) T)
  have hc:=history_rows C F T
  have hg:=standardPacked_good E F C T cs hp hc
  have hlen:cs.length=T+1:=((checkRows_exact _ _ _ _ _).mp hc).1
  have hmap:(cs.map (encodeWire .search C.q F.length T)).getD T dummyWire=encodeWire .search C.q F.length T c:=by
    simp [c,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem (show T<cs.length by omega)]
  rw [flag_eval,iterate_chain]
  change bitAt (standardPacked C F T cs) _ ↔ c.state=_
  unfold standardPacked bitAt
  rw [rowBaseN_exact,packed_state_bit hg le_rfl (by cases v <;>simp),hmap]
  change (oneHot (C.q+2) c.state).getD (if v then C.q else C.q+1) false=true↔_
  rw [oneHot_get (by cases v <;>simp <;>omega)]
  simp [eq_comm]

theorem coordinate_los (p:Formula)(N:NR)(S:SR)
    (hn:∀ j,Poly (ofSeq (N j)))(hs:∀ j,Poly (Len (ofStrings (S j))))
    (hc:∀ j,∀ᶠ i in (U:Filter Nat),Canon (S j i)):
    Eval canonicalCut (fun j=>⟨ofSeq (N j),hn j⟩)
      (fun j=>⟨ofStrings (S j),(canonS_rep _).mpr (hc j),hs j⟩) p ↔
      ∀ᶠ i in (U:Filter Nat),Eval stdModel (natAt N i) (strAt S i) p:=by
  rw [canonical_absoluteness]
  change Eval ambient (Nrep N) (Srep S) p↔_
  exact bounded_los _ _ _

def numSeq (C:Nat→Code)(F:Nat→Bits)(T:Nat→Nat):NR:=fun j i=>dynamicEnv (C i).q (width (C i).q) (F i).length (T i) j
def strSeq (C:Nat→Code)(E F:Nat→Bits)(T:Nat→Nat):SR:=fun j i=>traceStrings (E i) (history (C i) (F i) (T i)) (mark (F i)) j

theorem numSeq_retained (C:Nat→Code)(F:Nat→Bits)(T:Nat→Nat)
    (hq:Poly (ofSeq fun i=>(C i).q))(hn:Poly (ofSeq fun i=>(F i).length))(ht:Poly (ofSeq T)):
    ∀ j,Poly (ofSeq (numSeq C F T j)):=by
  intro j
  by_cases h0:j=0
  · simpa [numSeq,dynamicEnv,h0] using hq
  by_cases h1:j=1
  · subst j
    have hb:=poly_add_seq _ _ hq (std_poly 2)
    exact poly_initial hb ((leM_seq _ _).mpr (Filter.Eventually.of_forall fun i=>by
      change width (C i).q≤(C i).q+2
      unfold width
      have h:=Nat.log2_le_self ((C i).q+1)
      omega))
  by_cases h2:j=2
  · simpa [numSeq,dynamicEnv,h0,h1,h2] using hn
  · have he:numSeq C F T j=T:=by funext i;simp [numSeq,dynamicEnv,h0,h1,h2]
    rwa [he]

theorem strSeq_retained (C:Nat→Code)(E F:Nat→Bits)(T:Nat→Nat)
    (hE:Poly (Len (ofStrings E)))(hZ:Poly (Len (ofStrings fun i=>history (C i) (F i) (T i))))
    (hn:Poly (ofSeq fun i=>(F i).length)):
    ∀ j,Poly (Len (ofStrings (strSeq C E F T j))):=by
  intro j
  by_cases h0:j=0
  · simpa [strSeq,traceStrings,h0] using hE
  by_cases h1:j=1
  · simpa [strSeq,traceStrings,h0,h1] using hZ
  · have he:(fun i=> (mark (F i)).length)=(fun i=>(F i).length+1):=by funext i;simp [mark]
    change Poly (ofSeq (fun i=>(strSeq C E F T j i).length))
    simp only [strSeq,traceStrings,h0,h1,if_false,he]
    exact poly_add_seq _ _ hn (std_poly 1)

theorem strSeq_canon (C:Nat→Code)(E F:Nat→Bits)(T:Nat→Nat)(hE:∀ i,Canon (E i)):
    ∀ j,∀ᶠ i in (U:Filter Nat),Canon (strSeq C E F T j i):=by
  intro j
  apply Filter.Eventually.of_forall
  intro i
  by_cases h0:j=0
  · simpa [strSeq,traceStrings,h0] using hE i
  by_cases h1:j=1
  · simpa [strSeq,traceStrings,h0,h1] using history_canon (C i) (F i) (T i)
  · simp [strSeq,traceStrings,h0,h1,Canon,mark]

theorem literal_retained_history (C:Nat→Code)(E F:Nat→Bits)(T:Nat→Nat)
    (hp:∀ i,parseMarked .search (E i)=some (C i))(hEc:∀ i,Canon (E i))
    (hE:Poly (Len (ofStrings E)))(hq:Poly (ofSeq fun i=>(C i).q))
    (hn:Poly (ofSeq fun i=>(F i).length))(ht:Poly (ofSeq T)):
    let N:=numSeq C F T
    let S:=strSeq C E F T
    let hN:=numSeq_retained C F T hq hn ht
    let hS:=strSeq_retained C E F T hE (history_retained C E F T hp hq hn ht) hn
    let hC:=strSeq_canon C E F T hEc
    let ν:NEnv canonicalCut:=fun j=>⟨ofSeq (N j),hN j⟩
    let σ:SEnv canonicalCut:=fun j=>⟨ofStrings (S j),(canonS_rep _).mpr (hC j),hS j⟩
    Eval canonicalCut ν σ (validNativeTraceFormula .search) ∧
      ∀ v,Eval canonicalCut ν σ (flag v)↔
        ∀ᶠ i in (U:Filter Nat),(iterate (step .search (some (C i)) (F i))
          (initial .search (some (C i)) (T i)) (T i)).state=(if v then (C i).q else (C i).q+1):=by
  dsimp only
  have hN:=numSeq_retained C F T hq hn ht
  have hS:=strSeq_retained C E F T hE (history_retained C E F T hp hq hn ht) hn
  have hC:=strSeq_canon C E F T hEc
  constructor
  · rw [coordinate_los _ _ _ hN hS hC]
    exact Filter.Eventually.of_forall fun i=>(valid_native_formula_exact (hp i)).mpr (history_check _ _ _ _ (hp i))
  · intro v
    rw [coordinate_los _ _ _ hN hS hC]
    exact Filter.eventually_congr (Filter.Eventually.of_forall fun i=>history_flag_exact _ _ _ _ (hp i) v)

#print axioms flag_eval
#print axioms history_flag_exact
#print axioms coordinate_los
#print axioms numSeq_retained
#print axioms strSeq_retained
#print axioms strSeq_canon
#print axioms literal_retained_history
end
end PaperI.SparseCutTrace1073
