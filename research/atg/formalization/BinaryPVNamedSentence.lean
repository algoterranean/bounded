import BinaryPVNamedGrammar
import BinaryPVInheritedInduction

/-! Exact named binary N_term and its two actual models. All four
decision symbols are genuine intrinsic formed PV code, with the
original marked grammar and raw CYK algorithms. -/
namespace ATG.BinaryPVNamedSentence
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCut ATG.BinaryPVFOL
open ATG.BinaryPVNamedGrammar ATG.BinaryPVNamedPower ATG.BinaryPVNamedPowerExact
open ATG.BinaryPVGrammarIndependence ATG.BinaryPVInheritedInduction ATG.BinaryPVCompositional
open ATG.GrammarVPVNamed ATG.GrammarVPVSorted ATG.GrammarCut ATG.PowerGrammarHorizon
open ATG.GrammarRecords ATG.GrammarCYKAlgorithm
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
noncomputable section
set_option maxHeartbeats 1500000

def N_term:Form 0:=.not (.some (.and (.eq (.app validBinary ![.var 0]) ATG.BinaryPVBaseAxioms.one)
  (.all (.imp (.eq (.app markedCode ![.var 0]) ATG.BinaryPVBaseAxioms.one)
    (.eq (.app cykBinary ![.var 1,.var 0]) (.app rawPowerCode ![.var 0]))))))

def oneM (M:Structure):M.Carrier:=M.func .succ (fun _=>M.func .zero Fin.elim0)
def Total (M:Structure):Prop:=∃ G:M.Carrier,M.func validBinary ![G]=oneM M∧
  ∀ F:M.Carrier,M.func markedCode ![F]=oneM M→M.func cykBinary ![G,F]=M.func rawPowerCode ![F]

theorem N_term_sem (M:Structure):Holds M Fin.elim0 N_term↔¬Total M:=by
  change (¬∃ G:M.Carrier,
    value M (.app validBinary ![.var 0]) (extend G Fin.elim0)=value M ATG.BinaryPVBaseAxioms.one (extend G Fin.elim0)∧
    ∀ F:M.Carrier,value M (.app markedCode ![.var 0]) (extend F (extend G Fin.elim0))=
        value M ATG.BinaryPVBaseAxioms.one (extend F (extend G Fin.elim0))→
      value M (.app cykBinary ![.var 1,.var 0]) (extend F (extend G Fin.elim0))=
      value M (.app rawPowerCode ![.var 0]) (extend F (extend G Fin.elim0)))↔_
  simp only [one_value,Total,oneM]
  have h1 (G:M.Carrier):(fun j:Fin 1=>value M (![.var 0] j) (extend G Fin.elim0))= ![G]:=by
    funext j;rw [Fin.eq_zero j];rfl
  have h2 (F G:M.Carrier):(fun j:Fin 1=>value M (![.var 0] j) (extend F (extend G Fin.elim0)))= ![F]:=by
    funext j;rw [Fin.eq_zero j];rfl
  have h3 (F G:M.Carrier):(fun j:Fin 2=>value M (![.var 1,.var 0] j) (extend F (extend G Fin.elim0)))= ![G,F]:=by
    funext j;cases j using Fin.cases with
    | zero=>rfl
    | succ j=>rw [Fin.eq_zero j];rfl
  simp only [ATG.BinaryPVFOL.value,h1,h2,h3]

theorem markedBinary_exact (a:Nat):evalCode markedCode ![a]=bnum (decide (0<a.bits.length)):=by
  have h:![a]=(fun _:Fin 1=>a):=by funext j;rw [Fin.eq_zero j];rfl
  rw [h,markedCode,nz_exact]
  by_cases ha:a=0
  · simp [ha,bnum]
  · have hh:0<a.bits.length:=(marked_exact a).mp (by rw [markedCode,nz_exact,if_neg ha])
    simp [ha,hh,bnum]

theorem standard_total_false:¬Total standardStructure:=by
  rintro ⟨g,hg,he⟩
  change evalCode validBinary ![g]=1 at hg
  rw [validBinary_exact] at hg
  apply ATG.GrammarVPVNamed.std_false
  let G:Str:=⟨g.bits,bits_canon g⟩
  refine ⟨G,hg,?_⟩
  intro F hF
  let f:=decodeBits F.val
  have hf:f.bits=F.val:=decode_canon_bits _ F.property
  have hm:evalCode markedCode ![f]=1:=by rw [markedBinary_exact,hf];exact hF
  have hr:=he f hm
  change evalCode cykBinary ![g,f]=evalCode rawPowerCode ![f] at hr
  rw [cykBinary_exact,powBinary_exact,hf] at hr
  exact hr

theorem cutUnary_seq (f:Code 1)(x:Nat→Nat)(hx:Retained x):
    (cutCode f ![ofRetained x hx]).val=ofSeq (fun i=>evalCode f ![x i]):=by
  have he:![ofRetained x hx]=(fun _:Fin 1=>ofRetained x hx):=by funext j;rw [Fin.eq_zero j];rfl
  rw [he,cutCode_seq]
  congr 1;funext i
  congr 1;funext j;rw [Fin.eq_zero j];rfl

theorem cutBinary_seq (f:Code 2)(x y:Nat→Nat)(hx:Retained x)(hy:Retained y):
    (cutCode f ![ofRetained x hx,ofRetained y hy]).val=ofSeq (fun i=>evalCode f ![x i,y i]):=by
  let r:Fin 2→Nat→Nat:=![x,y]
  have hr:∀ j,Retained (r j):=by
    intro j;cases j using Fin.cases with
    | zero=>exact hx
    | succ j=>rw [Fin.eq_zero j];exact hy
  have he:![ofRetained x hx,ofRetained y hy]=(fun j=>ofRetained (r j) (hr j)):=by
    funext j;cases j using Fin.cases with
    | zero=>rfl
    | succ j=>rw [Fin.eq_zero j];rfl
  rw [he,cutCode_seq]
  congr 1;funext i
  congr 1;funext j;cases j using Fin.cases with
  | zero=>rfl
  | succ j=>rw [Fin.eq_zero j];rfl

def grammarSeq (i:Nat):Nat:=decodeBits (code (depth i))
theorem grammar_bits (i:Nat):(grammarSeq i).bits=code (depth i):=decode_canon_bits _ (code_canon _)
theorem grammar_retained:Retained grammarSeq:=by
  unfold Retained
  have he:(fun i=>(grammarSeq i).size)=fun i=>(code (depth i)).length:=by
    funext i;rw [←Nat.size_eq_bits_len,grammar_bits]
  rw [he]
  exact literal_grammar_retained

theorem cut_total_true:Total cutStructure:=by
  let g:=ofRetained grammarSeq grammar_retained
  refine ⟨g,?_,?_⟩
  · change cutCode validBinary ![g]=oneM cutStructure
    apply Subtype.ext
    rw [show oneM cutStructure=oneB from cut_zero_one.2]
    change (cutCode validBinary ![ofRetained grammarSeq grammar_retained]).val=ofSeq (fun _=>1)
    rw [cutUnary_seq,seq_eq]
    exact Filter.Eventually.of_forall fun i=>by rw [validBinary_exact,grammar_bits,code_decodes _ (ATG.GrammarBundleCut.depth_pos i)];rfl
  · intro F hm
    let r:=ATG.BinaryPVCut.rep F.val
    have hr:Retained r:=retained_rep F
    have he:F=ofRetained r hr:=Subtype.ext (rep_exact _).symm
    rw [he] at hm ⊢
    have hm':(cutCode markedCode ![ofRetained r hr]).val=ofSeq (fun _=>1):=by
      rw [show oneM cutStructure=oneB from cut_zero_one.2] at hm
      exact congrArg Subtype.val hm
    rw [cutUnary_seq,seq_eq] at hm'
    have hmark:∀ᶠ i in (U:Filter Nat),0<(r i).bits.length:=
      hm'.mono fun i hi=>(marked_exact (r i)).mp (by
        have hh:![r i]=(fun _:Fin 1=>r i):=by funext j;rw [Fin.eq_zero j];rfl
        rwa [←hh])
    have hp:Retained r:=hr
    obtain ⟨k,hk⟩:=hp
    have hh:=((leM_seq _ _).mp hk).and (polynomial_below_grammar_horizon k)
    apply Subtype.ext
    change (cutCode cykBinary ![ofRetained grammarSeq grammar_retained,ofRetained r hr]).val=
      (cutCode rawPowerCode ![ofRetained r hr]).val
    rw [cutBinary_seq,cutUnary_seq,seq_eq]
    exact (hmark.and hh).mono fun i hi=>by
      let n:=(r i).bits.length-1
      have hsize:(r i).size=(r i).bits.length:=(Nat.size_eq_bits_len _).symm
      have hbound:n<2^(depth i+1):=by dsimp [n];omega
      have hRec:recognizes (code (depth i)) (r i).bits n↔
          ATG.TwoSorted.Eval stdModel (fun _=>n) (fun _=>(r i).bits) P2Raw:=by
        rw [grammar_recognition _ _ _ (ATG.GrammarBundleCut.depth_pos i),P2Raw_standard]
        constructor
        · rintro ⟨h1,h2,⟨j,hj,hj'⟩,h3⟩
          exact ⟨h1,h2,⟨j,hj'⟩,h3⟩
        · rintro ⟨h1,h2,⟨j,hj⟩,h3⟩
          refine ⟨h1,h2,⟨j,?_,hj⟩,h3⟩
          by_contra hn
          have hp:=Nat.pow_le_pow_right (by decide:0<2) (show depth i+1≤j by omega)
          omega
      rw [cykBinary_exact,powBinary_exact,grammar_bits]
      exact congrArg bnum ((decisions_agree _ _ n).mpr hRec)

theorem N_term_standard:Holds standardStructure Fin.elim0 N_term:=
  (N_term_sem _).mpr standard_total_false
theorem N_term_cut:¬Holds cutStructure Fin.elim0 N_term:=fun h=>(N_term_sem _).mp h cut_total_true
theorem N_term_independent:¬ExtendedProvable N_term∧¬ExtendedProvable (.not N_term):=
  extended_independent _ N_term_standard N_term_cut

#print axioms N_term_sem
#print axioms markedBinary_exact
#print axioms standard_total_false
#print axioms cutUnary_seq
#print axioms cutBinary_seq
#print axioms grammar_bits
#print axioms grammar_retained
#print axioms cut_total_true
#print axioms N_term_standard
#print axioms N_term_cut
#print axioms N_term_independent
end
end ATG.BinaryPVNamedSentence
