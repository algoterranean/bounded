import PaperIIBinaryCarrier1071
import PaperIIICNExponentStd
import BinaryPVGrammarBits

/-! Actual represented canonical binary magnitude of every unary number
in the PCM source hull. The bit test is a pure bounded old-language
formula: use the genuine bounded exponent graph and a positive quotient
whose low bit is one. No unbounded exponentiation is added to the hull. -/
namespace ATG.PaperII.BinaryMagnitude1071
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.SourceV0Comprehension1070 ATG.PaperII.SourceOldBinding1069
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.StandardV0
open ATG.TwoSorted ATG.NonstandardStrings ATG.CanonicalStrings
open ATGPaperIIICNExponent ATGPaperIIICNExponentStd ATGPaperIIIPureBitLength
open ATGPaperIIIV0Arith
open ATG.BinaryPVCut ATG.BinaryPVGrammarBits ATG.PaperII.BinaryCarrier1071
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
abbrev Bits:=PaperI.Native.Bits

def expSub : Nat→NTerm:=fun i=>if i=0 then .var 1 else .var 0
def lenB : Formula := ATGPaperIIICNExponent.lenBit (PaperI.NativeFormula.free 0) (PaperI.NativeFormula.free 2) 0
def magnitudeBit:Formula:=.someLE (.var 1) (.and (subBound expSub id cnExp) lenB)

theorem term_sub_scope (t:NTerm){k l K L:Nat}(h:termScoped k l t)
    (ns:Nat→NTerm)(ss:Nat→Nat)(hn:∀ i<k,termScoped K L (ns i))(hs:∀ i<l,ss i<L):
    termScoped K L (subTerm ns ss t):=by
  induction t with
  | var i=>exact hn i h
  | zero|one=>trivial
  | add a b ha hb|mul a b ha hb=>exact ⟨ha h.1,hb h.2⟩
  | length i=>exact hs i h

theorem term_shift_scope (t:NTerm){k l:Nat}(h:termScoped k l t):termScoped (k+1) l (renameTerm Nat.succ id t):=by
  induction t with
  | var i=>change i<k at h;change i+1<k+1;omega
  | zero|one=>trivial
  | add a b ha hb|mul a b ha hb=>exact ⟨ha h.1,hb h.2⟩
  | length i=>exact h

theorem formula_sub_scope (p:Formula):
    ∀ {k l K L:Nat},formulaScoped k l p→∀ (ns:Nat→NTerm)(ss:Nat→Nat),
      (∀ i<k,termScoped K L (ns i))→(∀ i<l,ss i<L)→formulaScoped K L (subBound ns ss p):=by
  induction p with
  | falsum|truth=>intros;trivial
  | eq a b|le a b=>intro k l K L h ns ss hn hs;exact ⟨term_sub_scope a h.1 ns ss hn hs,term_sub_scope b h.2 ns ss hn hs⟩
  | strEq i j=>intro k l K L h ns ss hn hs;exact ⟨hs i h.1,hs j h.2⟩
  | bit a j=>intro k l K L h ns ss hn hs;exact ⟨term_sub_scope a h.1 ns ss hn hs,hs j h.2⟩
  | not p ih=>intro k l K L h ns ss hn hs;exact ih h ns ss hn hs
  | and p q hp hq|or p q hp hq|implies p q hp hq=>
    intro k l K L h ns ss hn hs;exact ⟨hp h.1 ns ss hn hs,hq h.2 ns ss hn hs⟩
  | allLE t p ih|someLE t p ih=>
    intro k l K L h ns ss hn hs
    refine ⟨term_sub_scope t h.1 ns ss hn hs,ih h.2 (liftNN ns) ss ?_ hs⟩
    intro i hi
    cases i with
    | zero=>change 0<K+1;omega
    | succ i=>exact term_shift_scope _ (hn i (by omega))

theorem magnitude_scoped:formulaScoped 2 2 magnitudeBit:=by
  change 1<2∧formulaScoped 3 2 (subBound expSub id cnExp)∧formulaScoped 3 2 lenB
  refine ⟨by decide,formula_sub_scope cnExp cnExp_scoped expSub id ?_ ?_,?_⟩
  · intro i hi
    unfold expSub;split <;>simp [termScoped]
  · intro i hi;omega
  · simp [lenB,ATGPaperIIICNExponent.lenBit,rem,qr,formulaScoped,termScoped,
      PaperI.NativeFormula.existsN,PaperI.NativeFormula.free,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
      PaperI.NativeFormula.eq,PaperI.NativeFormula.lt,PaperI.NativeFormula.add,PaperI.NativeFormula.mul,
      PaperI.NativeFormula.zero,PaperI.NativeFormula.one,PaperI.NativeFormula.numeral,PaperI.NativeFormula.natTerm_scoped]

theorem lenB_exact (u j a:Nat)(s:ATG.TwoSorted.SEnv PaperI.NativeFormula.listModel):
    Eval PaperI.NativeFormula.listModel (push u (push j (fun _=>a))) s lenB↔LenBitN u a:=by
  simp [lenB,LenBitN,QRN,RemN,lenBit,rem,qr,PaperI.NativeFormula.existsN,
    PaperI.NativeFormula.free,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.eq,PaperI.NativeFormula.lt,PaperI.NativeFormula.le,
    PaperI.NativeFormula.add,PaperI.NativeFormula.mul,PaperI.NativeFormula.zero,PaperI.NativeFormula.one,
    PaperI.NativeFormula.numeral,Eval,evalTerm,push,PaperI.NativeFormula.listModel,
    PaperI.NativeFormula.eval_natTerm_expanded,Nat.lt_iff_le_and_ne]

theorem magBit_standard (a j:Nat)(s:ATG.TwoSorted.SEnv stdCanonical):
    Eval stdCanonical (push j (fun _=>a)) s magnitudeBit↔rawBit j a.bits:=by
  rw [PaperI.PrefixStandard.std_evalI]
  change (∃ u≤a,Eval PaperI.NativeFormula.listModel
    (push u (push j (fun _=>a))) _ (subBound expSub id cnExp)∧
      Eval PaperI.NativeFormula.listModel (push u (push j (fun _=>a))) _ lenB)↔_
  have hex (u:Nat):Eval PaperI.NativeFormula.listModel (push u (push j (fun _=>a)))
      (fun i=>(s i).val) (subBound expSub id cnExp)↔u=2^j:=by
    rw [eval_subBound]
    have he:subNEnv PaperI.NativeFormula.listModel (push u (push j (fun _=>a)))
        (fun i=>(s i).val) expSub=pairEnv j u:=by
      funext i;cases i <;>rfl
    rw [he]
    exact cnExp_standard_exact j u _
  simp only [hex,lenB_exact]
  constructor
  · rintro ⟨u,_,rfl,h⟩
    have hh:=(lenBit_power_iff j a).mp h
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at hh
    exact (rawBit_numeric a j).mpr hh
  · intro hb
    have h:=(rawBit_numeric a j).mp hb
    have hle:2^j≤a:=by
      by_contra hh
      have hd:a/2^j=0:=Nat.div_eq_of_lt (by omega)
      unfold msp at h;rw [hd] at h;contradiction
    refine ⟨2^j,hle,rfl,(lenBit_power_iff j a).mpr ?_⟩
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
    exact h

def unaryMagRep (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(A:TRep U g .num):TRep U g .str:=
  compWitness U g cl 1 magnitudeBit (fun _=>A)
    (fun _=>⟨fun _=>⟨[],Or.inl rfl⟩,cl.emptyName⟩) A

theorem unaryMag_exact (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(A:TRep U g .num)(x:Bits):
    (unaryMagRep U g cl A).1 x=canonBits (A.1 x):=by
  apply Subtype.ext
  apply canon_ext ((unaryMagRep U g cl A).1 x).property (bits_canon _)
  intro j
  unfold unaryMagRep
  rw [witness_bit U g cl 1 magnitudeBit _ _ _ x j magnitude_scoped,magBit_standard]
  constructor
  · exact And.right
  · intro h
    have hl:=rawBit_lt h
    have hs:=size_self_le (A.1 x)
    rw [Nat.size_eq_bits_len] at hl
    exact ⟨by omega,h⟩

theorem magnitude_represented (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(A:TRep U g .num):
    TypedRep U g .str (fun x=>canonBits (A.1 x)):=by
  apply typed_saturate U g (unaryMagRep U g cl A).2
  exact U.mono (fun x _=>(unaryMag_exact U g cl A x).symm) U.whole

def magnitude (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(x:(oldModel U g cl).Num):BCar U g:=
  bqrep (chooseRep x).1 (magnitude_represented U g cl (chooseRep x))

theorem magnitude_qrep (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g)(A:TRep U g .num):
    magnitude U g cl (qrep A.1 A.2)=bqrep A.1 (magnitude_represented U g cl A):=by
  apply (bqrep_eq _ _ _ _).mpr
  exact (qrep_eq _ _ _ _).mp (chooseRep_eq (qrep A.1 A.2))

theorem magnitude_inj (U:Large Bits)(g:Nat→Routine)(cl:CNClosed U g):
    Function.Injective (magnitude U g cl):=by
  intro a b h
  have he:EqU U (chooseRep a).1 (chooseRep b).1:=(bqrep_eq _ _ _ _).mp h
  rw [←chooseRep_eq a,←chooseRep_eq b]
  exact (qrep_eq _ _ _ _).mpr he

#print axioms term_sub_scope
#print axioms term_shift_scope
#print axioms formula_sub_scope
#print axioms magnitude_scoped
#print axioms lenB_exact
#print axioms magBit_standard
#print axioms unaryMag_exact
#print axioms magnitude_represented
#print axioms magnitude_qrep
#print axioms magnitude_inj
end
end ATG.PaperII.BinaryMagnitude1071
