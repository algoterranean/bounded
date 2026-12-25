import PaperISparseCut1074

namespace PaperI.SparseCutSuccess1074
open PaperI.Native PaperI.RankFormula PaperI.TransitionProof
open PaperI.SparseEnumeration1072 PaperI.SparseCounterCode1072 PaperI.SparseHorizon1073
open PaperI.SparsePair1073 PaperI.SparseRecord1074 PaperI.SparseSyntax1074 PaperI.SparseClosure1074
open PaperI.SparseCut1074 PaperI.SparseCutTrace1073
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.CanonicalStrings
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.GrammarCut ATG.PowerGrammarHorizon Filter
open ATG.PaperII.Loader
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem liftRecord (C:Nat→Code)(E F:Nat→Bits)(T:Nat→Nat)
    (hp:∀i,parseMarked .search (E i)=some (C i))
    (q b n t:canonicalCut.Num)(e z f:canonicalCut.Str)
    (hq:q.val=ofSeq (fun i=>(C i).q))(hb:b.val=ofSeq (fun i=>width (C i).q))
    (hn:n.val=ofSeq (fun i=>(F i).length))(ht:t.val=ofSeq T)
    (he:e.val=ofStrings E)(hz:z.val=ofStrings (fun i=>history (C i) (F i) (T i)))
    (hf:f.val=ofStrings (fun i=>mark (F i))):
    ValidRecord canonicalCut q b n t e z f ∧
      ∀ v,Verdict canonicalCut q b n t e z f v↔∀ᶠ i in (U:Filter Nat),
        finalState (C i) (F i) (T i)=if v then (C i).q else (C i).q+1:=by
  have hN:∀ j,ofSeq (numSeq C F T j)=(dynNEnv canonicalCut q b n t j).val:=by
    intro j
    by_cases h0:j=0 <;>by_cases h1:j=1 <;>by_cases h2:j=2 <;>simp [numSeq,dynamicEnv,dynNEnv,h0,h1,h2,hq,hb,hn,ht] <;>first | rfl | (congr 1;funext i;simp [numSeq,dynamicEnv,h0,h1,h2])
  have hS:∀ j,ofStrings (strSeq C E F T j)=(dynSEnv canonicalCut e z f j).val:=by
    intro j
    by_cases h0:j=0 <;>by_cases h1:j=1 <;>simp [strSeq,traceStrings,dynSEnv,h0,h1,he,hz,hf] <;>first | rfl | (congr 1;funext i;simp [strSeq,traceStrings,h0,h1])
  refine ⟨?_,?_⟩
  · unfold ValidRecord
    rw [eval_rep _ _ _ _ _ hN hS]
    exact Filter.Eventually.of_forall fun i=>Or.inl ((PaperI.LiveProof.valid_native_formula_exact (hp i)).mpr (history_check _ _ _ _ (hp i)))
  · intro v
    unfold Verdict
    rw [eval_rep _ _ _ _ _ hN hS]
    exact Filter.eventually_congr (Filter.Eventually.of_forall fun i=>history_flag_exact _ _ _ _ (hp i) v)

def refCut (R:Code):canonicalCut.Str:=cutS (fun _=>markedCode .search R) (std_poly _) (fun _=>Or.inr (by unfold markedCode mark;rw [List.getLast?_append];rfl))
def coeffCut (s:Nat):canonicalCut.Num:=cutN (fun _=>coeff s) (std_poly _)

theorem cut_success (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s)
    (F:canonicalCut.Str)(hF:Guard canonicalCut F):
    Success canonicalCut s a (retainedCode s) F (refCut R) (coeffCut s):=by
  obtain ⟨f,hf,hp⟩:=raw_rep F hF
  let C:=fun i=>nativeCode s (depth i)
  let E:=fun i=>marked s (depth i)
  let t:=fun i=>clock s (f i).length
  let u:=fun i=>((f i).length+2)^a
  have hq:Poly (ofSeq fun i=>(C i).q):=
    poly_add_seq _ _ (poly_mul_seq (fun _=>2) depth (std_poly 2) (⟨2,leM_refl _⟩:Poly (ofSeq depth))) (std_poly 36)
  have hb:Poly (ofSeq fun i=>width (C i).q):=poly_initial (poly_add_seq _ _ hq (std_poly 2))
    ((leM_seq _ _).mpr (Filter.Eventually.of_forall fun i=>by unfold width;have h:=Nat.log2_le_self ((C i).q+1);omega))
  let Q:=cutN _ hq
  let B:=cutN _ hb
  let N:=cutN _ hp
  let Qr:=cutN (fun _=>R.q) (std_poly _)
  let Br:=cutN (fun _=>width R.q) (std_poly _)
  let Tc:=cutN t (clock_retained s f hp)
  let Tr:=cutN u (poly_pow_seq _ (poly_add_seq _ _ hp (std_poly 2)) a)
  let Z:=cutS (fun i=>history (C i) (f i) (t i)) (sparse_history_retained s f hp) (fun i=>history_canon _ _ _)
  let W:=cutS (fun i=>history R (f i) (u i)) (reference_retained s R a href f hp) (fun i=>history_canon _ _ _)
  have hTc:clk canonicalCut N (coeffCut s) s=Tc:=by
    apply Subtype.ext
    rw [cut_clk]
    apply (seq_eq _ _).mpr
    have hN:∀ᶠ i in (U:Filter Nat),nr N i=(f i).length:=(seq_eq _ _).mp (nr_exact N)
    have hc:∀ᶠ i in (U:Filter Nat),nr (coeffCut s) i=coeff s:=(seq_eq _ _).mp (nr_exact _)
    exact (hN.and hc).mono fun i hi=>by simp [hi.1,hi.2,t,clock]
  have hTr:rclk canonicalCut N a=Tr:=by
    apply Subtype.ext
    rw [cut_rclk]
    apply (seq_eq _ _).mpr
    have hN:∀ᶠ i in (U:Filter Nat),nr N i=(f i).length:=(seq_eq _ _).mp (nr_exact N)
    exact hN.mono fun i hi=>by simp [hi,u]
  have hc:=liftRecord C E f t (fun i=>SparseCounterCode1072.marked_valid s (depth i)) Q B N Tc (retainedCode s) Z F rfl rfl rfl rfl rfl rfl hf.symm
  have hr:=liftRecord (fun _=>R) (fun _=>markedCode .search R) f u (fun _=>serialize_exact _ _ href.1) Qr Br N Tr (refCut R) W F rfl rfl rfl rfl rfl rfl hf.symm
  refine ⟨Q,B,Qr,Br,N,Z,W,?_⟩
  rw [hTc,hTr]
  refine ⟨hc.1,hr.1,?_,?_,?_⟩
  · unfold SparseSyntax1074.Term
    rw [hr.2,hr.2]
    have hh: (∀ᶠ i in (U:Filter Nat), D s (f i)=true)∨(∀ᶠ i in (U:Filter Nat),D s (f i)=false):=by
      have h : ∀ᶠ i in (U:Filter Nat), D s (f i)=true∨D s (f i)=false:=Filter.Eventually.of_forall fun i=>by cases D s (f i)<;>simp
      exact Ultrafilter.eventually_or.mp h
    rcases hh with hh|hh
    · left;exact hh.mono fun i hi=>by rw [href.2.2,hi]
    · right;exact hh.mono fun i hi=>by rw [href.2.2,hi]
  · unfold SparseSyntax1074.Term
    rw [hc.2,hc.2]
    have hh:∀ᶠ i in (U:Filter Nat),finalState (C i) (f i) (t i)=q (depth i)∨finalState (C i) (f i) (t i)=q (depth i)+1:=
      (cofinal_horizon f hp).mono fun i hi=>by rw [approximant_state s (depth i) (f i) hs hi];cases D s (f i)<;>simp
    exact Ultrafilter.eventually_or.mp hh
  · rw [hc.2,hr.2]
    exact Filter.eventually_congr ((eventual_agreement s R a href hs f hp).mono fun i hi=>hi true)

theorem cut_T (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s)(ν:NEnv canonicalCut)(σ:SEnv canonicalCut):
    Holds canonicalCut ν σ (T s a (markedCode .search R)):=by
  apply (T_sem _ _ _ _ _ _).mpr
  refine ⟨refCut R,(cut_lit _ _).mpr rfl,retainedCode s,coeffCut s,?_,fun F hF=>cut_success s a R href hs F hF⟩
  intro h
  have he:ofSeq (fun _=>coeff s)=ofSeq (fun _=>0):=congrArg Subtype.val h
  have hh:∀ᶠ i in (U:Filter Nat),coeff s=0:=(seq_eq _ _).mp he
  have hn:coeff s≠0:=by unfold coeff;split <;>decide
  have hfalse:∀ᶠ i in (U:Filter Nat),False:=hh.mono fun i hi=>hn hi
  exact (Filter.Eventually.exists hfalse).elim (fun _ h=>h)

#print axioms liftRecord
#print axioms cut_success
#print axioms cut_T
end
end PaperI.SparseCutSuccess1074
