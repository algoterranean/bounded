import PaperISparseStandard1074
import MonotoneTV0

namespace PaperI.SparseCut1074
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof
open PaperI.SparseEnumeration1072 PaperI.SparseCounterCode1072 PaperI.SparseHorizon1073
open PaperI.SparsePair1073 PaperI.SparseRecord1074 PaperI.SparseSyntax1074 PaperI.SparseClosure1074 PaperI.SparseStandard1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.CanonicalStrings
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.GrammarCut ATG.PowerGrammarHorizon Filter
open ATG.PaperII.Loader
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def nr (x:canonicalCut.Num):Nat→Nat:=Classical.choose (exists_seq x.val)
def sr (x:canonicalCut.Str):Nat→Bits:=Classical.choose (Quotient.exists_rep x.val)
theorem nr_exact (x:canonicalCut.Num):ofSeq (nr x)=x.val:=Classical.choose_spec (exists_seq x.val)
theorem sr_exact (x:canonicalCut.Str):ofStrings (sr x)=x.val:=Classical.choose_spec (Quotient.exists_rep x.val)

theorem eval_rep (p:Formula)(ν:NEnv canonicalCut)(σ:SEnv canonicalCut)(N:NR)(S:SR)
    (hn:∀ j,ofSeq (N j)=(ν j).val)(hs:∀ j,ofStrings (S j)=(σ j).val):
    Eval canonicalCut ν σ p↔∀ᶠ i in (U:Filter Nat),Eval listModel (natAt N i) (strAt S i) p:=by
  rw [canonical_absoluteness]
  have hN:canonicalInclusion.nImage ν=Nrep N:=by funext j;exact (hn j).symm
  have hS:canonicalInclusion.sImage σ=Srep S:=by funext j;exact (hs j).symm
  rw [hN,hS]
  exact bounded_los _ _ _

theorem cut_lit (R:canonicalCut.Str)(w:Bits):
    Lit canonicalCut R w↔R.val=ofStrings (fun _=>w):=by
  unfold Lit
  rw [eval_rep _ _ _ (fun _ _=>0) (fun _=>sr R) (fun _=>rfl) (fun _=>sr_exact R)]
  change (∀ᶠ i in (U:Filter Nat),Eval listModel (fun _=>listModel.zero) (fun _=>sr R i) (literalWord w))↔_
  have he:∀ᶠ i in (U:Filter Nat), (Eval listModel (fun _=>listModel.zero) (fun _=>sr R i) (literalWord w)↔sr R i=w):=
    Filter.Eventually.of_forall fun i=>literal_exact _ _ _ _ rfl
  rw [Filter.eventually_congr he,←str_seq_eq, sr_exact]

/-- Each valid marked cut word is represented by actual marked finite raw
words with retained raw length. -/
theorem raw_rep (F:canonicalCut.Str)(hF:Guard canonicalCut F):
    ∃ f:Nat→Bits,ofStrings (fun i=>mark (f i))=F.val∧Poly (ofSeq fun i=>(f i).length):=by
  obtain ⟨n,_,hlen,hbit⟩:=hF
  let f:=fun i=>(sr F i).take (nr n i)
  have hL:ofSeq (fun i=>(sr F i).length)=ofSeq (fun i=>nr n i+1):=by
    change Len (ofStrings (sr F))=_
    rw [sr_exact,←addM_seq,nr_exact]
    exact congrArg Subtype.val hlen
  have hB:∀ᶠ i in (U:Filter Nat),bitAt (sr F i) (nr n i):=by
    change canonicalCut.bit n F at hbit
    change Bit n.val F.val at hbit
    rw [←nr_exact n,←sr_exact F] at hbit
    exact hbit
  have h:=((seq_eq _ _).mp hL).and hB |>.mono fun i hi=>PaperI.HardNative.marked_of_length_bit (sr F i) (nr n i) hi.1 hi.2
  refine ⟨f,?_,?_⟩
  · rw [←sr_exact F]
    exact (str_seq_eq _ _).mpr (h.mono fun i hi=>hi.1.symm)
  · have he:ofSeq (fun i=>(f i).length)=n.val:=by
      rw [←nr_exact n];exact (seq_eq _ _).mpr (h.mono fun i hi=>hi.2)
    rw [he]
    exact n.property

def cutN (f:Nat→Nat)(h:Poly (ofSeq f)):canonicalCut.Num:=⟨ofSeq f,h⟩
def cutS (f:Nat→Bits)(h:Poly (Len (ofStrings f)))(hc:∀ i,Canon (f i)):canonicalCut.Str:=
  ⟨ofStrings f,(canonS_rep _).mpr (Filter.Eventually.of_forall hc),h⟩

theorem cut_pow (d:Nat)(f:Nat→Nat)(h:Poly (ofSeq f)):
    (powM canonicalCut (cutN f h) d).val=ofSeq (fun i=>f i^d):=by
  induction d with
  | zero=>rfl
  | succ d ih=>
    change mulM (ofSeq f) (powM canonicalCut (cutN f h) d).val=_
    rw [ih,mulM_seq]
    exact congrArg ofSeq (funext fun i=>by rw [pow_succ,Nat.mul_comm])

theorem cut_clk (n c:canonicalCut.Num)(d:Nat):
    (clk canonicalCut n c d).val=ofSeq (fun i=>nr c i*(nr n i+2)^d):=by
  have hbase:(canonicalCut.add n (canonicalCut.add canonicalCut.one canonicalCut.one)).val=ofSeq (fun i=>nr n i+2):=by
    change addM n.val (addM (standard 1) (standard 1))=_
    rw [←nr_exact n]; unfold standard; rw [addM_seq,addM_seq]
  unfold clk
  change mulM c.val (powM canonicalCut _ d).val=_
  have hC:canonicalCut.add n (canonicalCut.add canonicalCut.one canonicalCut.one)=cutN _ (hbase ▸ (canonicalCut.add n (canonicalCut.add canonicalCut.one canonicalCut.one)).property):=Subtype.ext hbase
  rw [hC,cut_pow,←nr_exact c,mulM_seq]

theorem cut_rclk (n:canonicalCut.Num)(d:Nat):
    (rclk canonicalCut n d).val=ofSeq (fun i=>(nr n i+2)^d):=by
  have hbase:(canonicalCut.add n (canonicalCut.add canonicalCut.one canonicalCut.one)).val=ofSeq (fun i=>nr n i+2):=by
    change addM n.val (addM (standard 1) (standard 1))=_
    rw [←nr_exact n]; unfold standard; rw [addM_seq,addM_seq]
  unfold rclk
  have hC:canonicalCut.add n (canonicalCut.add canonicalCut.one canonicalCut.one)=cutN _ (hbase ▸ (canonicalCut.add n (canonicalCut.add canonicalCut.one canonicalCut.one)).property):=Subtype.ext hbase
  rw [hC,cut_pow]

theorem record_los (q b n t:canonicalCut.Num)(E Z F:canonicalCut.Str)(p:Formula):
    Eval canonicalCut (dynNEnv canonicalCut q b n t) (dynSEnv canonicalCut E Z F) p↔
      ∀ᶠ i in (U:Filter Nat),Eval listModel (dynamicEnv (nr q i) (nr b i) (nr n i) (nr t i)) (traceStrings (sr E i) (sr Z i) (sr F i)) p:=by
  apply (eval_rep _ _ _ (fun j i=>dynamicEnv (nr q i) (nr b i) (nr n i) (nr t i) j)
    (fun j i=>traceStrings (sr E i) (sr Z i) (sr F i) j) ?_ ?_)
  · intro j
    by_cases h0:j=0 <;>by_cases h1:j=1 <;>by_cases h2:j=2 <;>simp [dynamicEnv,dynNEnv,h0,h1,h2,nr_exact]
  · intro j
    by_cases h0:j=0 <;>by_cases h1:j=1 <;>simp [traceStrings,dynSEnv,h0,h1,sr_exact]

#print axioms nr_exact
#print axioms sr_exact
#print axioms eval_rep
#print axioms cut_lit
#print axioms raw_rep
#print axioms cut_pow
#print axioms cut_clk
#print axioms cut_rclk
#print axioms record_los
end
end PaperI.SparseCut1074
