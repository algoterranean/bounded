import GrammarBundle

/-! Full literal bundle agreement in the actual canonical polynomial cut. -/
namespace ATG.GrammarBundleCut
open ATG.TwoSorted ATG.GrammarBundle ATG.GrammarRecords ATG.GrammarCut
open ATG.GrammarCYK ATG.GrammarPackedFields ATG.GrammarRuleProjection
open ATG.GrammarPhysicalRows ATG.PowerGrammarHorizon ATG.MonotoneTV0
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
noncomputable section

def Q (i : Nat) := depth i+1
def Wd (i : Nat) := width (Q i)
def Rn (i : Nat) := (gRules (depth i)).length
def Z (i : Nat) := 2^(Wd i)
def GG (i : Nat) := code (depth i)
def DD (i : Nat) := packedTable (Q i) (Wd i) (GG i)
def WW (i : Nat) := ATG.GrammarWidth.widthTable (Q i) (Wd i)
def TT (i : Nat) := terminalTable (Q i) (gRules (depth i))
def BB (i : Nat) := binaryTable (Q i) (gRules (depth i))
def CC (f : Nat→Nat) (g : Nat→List Bool) (i : Nat) :=
  ATG.GrammarCYK.table (Q i) (f i) (gRules (depth i)) (g i)

theorem depth_pos (i : Nat) : 1≤depth i := by
  unfold depth
  exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))

theorem bundle_coordinate (i n : Nat) (F : List Bool)
    (hF : F.length=n+1) (hmark : rawBit n F) (horizon : n<2^(depth i+1)) :
    Eval stdModel (nEnv (Q i) (Wd i) (Rn i) 0 (Z i) n)
      (sEnv (DD i) (GG i) (WW i) (TT i) (BB i)
        (ATG.GrammarCYK.table (Q i) n (gRules (depth i)) F) F) bundle := by
  let C := ATG.GrammarCYK.table (Q i) n (gRules (depth i)) F
  have hd := code_decodes (depth i) (depth_pos i)
  have hG : Eval stdModel (nEnv (Q i) (Wd i) (Rn i) 0 (Z i) n)
      (sEnv (DD i) (GG i) (WW i) (TT i) (BB i) C F) grammar :=
    grammar_complete C F (by omega) hd
  have hC : Check (Q i) n (gRules (depth i)) F C := ATG.GrammarCYK.table_check _ _ _ _ (by omega)
    (fun r hr=>gRules_valid _ r hr (depth_pos i))
  have hcyk := (cyk_standard (Q i) (Wd i) (Rn i) 0 (Z i) n (DD i) (GG i) (WW i) (TT i) (BB i) C F
    (gRules (depth i)) (by omega) (ruleTables_correct _ _)).mpr hC
  have hP :
      recognizes (GG i) F n ↔ Eval stdModel (fun _=>n) (fun _=>F) P2Raw := by
    unfold GG
    rw [grammar_recognition (depth i) n F (depth_pos i),P2Raw_standard]
    constructor
    · rintro ⟨h1,h2,⟨k,hk,hk'⟩,h3⟩
      exact ⟨h1,h2,⟨k,hk'⟩,h3⟩
    · rintro ⟨h1,h2,⟨k,hk⟩,h3⟩
      refine ⟨h1,h2,⟨k,?_,hk⟩,h3⟩
      by_contra h
      have hp := Nat.pow_le_pow_right (by decide : 0<2) (show depth i+1≤k by omega)
      omega
  have hr := coordinate_root_correct (depth i) n F (depth_pos i) hF hmark
  change (recognizes (GG i) F n ↔ 0<n ∧ bitAt C 0 0 n) at hr
  have hagree : Eval stdModel (nEnv (Q i) (Wd i) (Rn i) 0 (Z i) n)
      (sEnv (DD i) (GG i) (WW i) (TT i) (BB i) C F) root ↔
      Eval stdModel (nEnv (Q i) (Wd i) (Rn i) 0 (Z i) n)
      (sEnv (DD i) (GG i) (WW i) (TT i) (BB i) C F) target := by
    rw [root_standard,target_standard]
    simp only [Nat.zero_ne_one,and_false,false_or]
    exact hr.symm.trans hP
  exact ⟨hG,⟨hF,hmark⟩,hcyk,⟨hagree.mp,hagree.mpr⟩⟩

theorem poly_of_bound (f g : Nat→Nat) (hg : Poly (ofSeq g)) (h : ∀ i,f i≤g i) :
    Poly (ofSeq f) := poly_initial hg ((leM_seq _ _).mpr (Filter.Eventually.of_forall h))

theorem q_poly : Poly (ofSeq Q) :=
  poly_add_seq depth (fun _=>1) ⟨2,leM_refl _⟩ (std_poly 1)

theorem w_poly : Poly (ofSeq Wd) := by
  apply poly_of_bound _ (fun i=>Q i+1) (poly_add_seq Q (fun _=>1) q_poly (std_poly 1))
  intro i; unfold Wd width; have := Nat.log2_le_self (Q i); omega

theorem rn_poly : Poly (ofSeq Rn) := by
  apply poly_of_bound _ (fun i=>2*depth i+1)
  · exact poly_add_seq _ _ (poly_mul_seq (fun _=>2) depth (std_poly 2) ⟨2,leM_refl _⟩) (std_poly 1)
  · intro i; unfold Rn; rw [rule_count _ (depth_pos i)]

theorem z_poly : Poly (ofSeq Z) := by
  apply poly_of_bound _ (fun i=>2*Q i) (poly_mul_seq (fun _=>2) Q (std_poly 2) q_poly)
  intro i
  exact (ATG.GrammarWidth.widthTable_valid (Q i) (by unfold Q; omega)).2.2.2.1

theorem poly_length_of_bound (f : Nat→List Bool) (g : Nat→Nat) (hg : Poly (ofSeq g))
    (h : ∀ i,(f i).length≤g i) : Poly (Len (ofStrings f)) := by
  exact poly_initial hg ((leM_seq _ _).mpr (Filter.Eventually.of_forall h))

theorem dd_poly : Poly (Len (ofStrings DD)) := by
  have hG : Poly (ofSeq fun i=>(GG i).length) := by
    exact literal_grammar_retained
  have hidx := poly_pair_seq _ Q (poly_pair_seq _ Wd hG w_poly) q_poly
  exact poly_length_of_bound DD _ (poly_add_seq _ (fun _=>1) hidx (std_poly 1))
    (fun i=>packedTable_length _ _ _)

theorem ww_poly : Poly (Len (ofStrings WW)) := by
  have h1 := poly_add_seq Wd (fun _=>1) w_poly (std_poly 1)
  have h2 := poly_add_seq (fun i=>2*Q i) (fun _=>1)
    (poly_mul_seq (fun _=>2) Q (std_poly 2) q_poly) (std_poly 1)
  exact poly_length_of_bound WW _ (poly_mul_seq _ _ h1 h2)
    (fun i=>ATG.GrammarWidth.widthTable_length _ _)

theorem tt_poly : Poly (Len (ofStrings TT)) := by
  exact poly_length_of_bound TT _ (poly_add_seq _ (fun _=>1)
    (poly_pair_seq Q (fun _=>1) q_poly (std_poly 1)) (std_poly 1))
    (fun i=>terminalTable_length _ _)

theorem bb_poly : Poly (Len (ofStrings BB)) := by
  exact poly_length_of_bound BB _ (poly_add_seq _ (fun _=>1)
    (poly_pair_seq _ Q (poly_pair_seq Q Q q_poly q_poly) q_poly) (std_poly 1))
    (fun i=>binaryTable_length _ _)

def qCut : canonicalCut.Num := ⟨ofSeq Q,q_poly⟩
def wCut : canonicalCut.Num := ⟨ofSeq Wd,w_poly⟩
def mCut : canonicalCut.Num := ⟨ofSeq Rn,rn_poly⟩
def zCut : canonicalCut.Num := ⟨ofSeq Z,z_poly⟩
def eCut : canonicalCut.Num := ⟨standard 0,std_poly 0⟩
def dCut : canonicalCut.Str := ⟨ofStrings DD,(canonS_rep _).mpr (Filter.Eventually.of_forall fun _=>trim_canon _),dd_poly⟩
def wCertCut : canonicalCut.Str := ⟨ofStrings WW,(canonS_rep _).mpr (Filter.Eventually.of_forall fun _=>trim_canon _),ww_poly⟩
def tCut : canonicalCut.Str := ⟨ofStrings TT,(canonS_rep _).mpr (Filter.Eventually.of_forall fun _=>trim_canon _),tt_poly⟩
def bCut : canonicalCut.Str := ⟨ofStrings BB,(canonS_rep _).mpr (Filter.Eventually.of_forall fun _=>trim_canon _),bb_poly⟩
def cutN (a : canonicalCut.Num) : NEnv canonicalCut :=
  fun j=>if j=0 then qCut else if j=1 then wCut else if j=2 then mCut else if j=3 then eCut else if j=4 then zCut else a
def cutS (C F : canonicalCut.Str) : SEnv canonicalCut :=
  fun j=>if j=0 then dCut else if j=1 then literalGrammar else if j=2 then wCertCut else if j=3 then tCut else if j=4 then bCut else if j=5 then C else F

/-- Actual full marked grammar/certificate/complete membership bundle in the
real cut, with one fixed grammar and fixed decoding and rule arrays. -/
theorem cut_bundle_total (a : canonicalCut.Num) (F : canonicalCut.Str)
    (f : Nat→Nat) (g : Nat→List Bool)
    (hf : ofSeq f=a.val) (hg : ofStrings g=F.val)
    (hm : ∀ᶠ i in (U : Filter Nat),(g i).length=f i+1 ∧ rawBit (f i) (g i)) :
    ∃ C : canonicalCut.Str, Eval canonicalCut (cutN a) (cutS C F) bundle := by
  let C : canonicalCut.Str := ⟨ofStrings (CC f g),
    (canonS_rep _).mpr (Filter.Eventually.of_forall fun _=>trim_canon _),
    complete_table_retained a.val a.property f g hf⟩
  refine ⟨C, (canonical_absoluteness _ _ _).mpr ?_⟩
  let nr : NR := fun j=>if j=0 then Q else if j=1 then Wd else if j=2 then Rn else
    if j=3 then (fun _=>0) else if j=4 then Z else f
  let sr : SR := fun j=>if j=0 then DD else if j=1 then GG else if j=2 then WW else
    if j=3 then TT else if j=4 then BB else if j=5 then CC f g else g
  have hn : canonicalInclusion.nImage (cutN a)=Nrep nr := by
    funext j
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> by_cases h2 : j=2 <;>
      by_cases h3 : j=3 <;> by_cases h4 : j=4 <;>
      simp [cutN,nr,InitialEmbedding.nImage,canonicalInclusion,Nrep,qCut,wCut,mCut,eCut,zCut,h0,h1,h2,h3,h4,hf,standard]
  have hs : canonicalInclusion.sImage (cutS C F)=Srep sr := by
    funext j
    by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> by_cases h2 : j=2 <;>
      by_cases h3 : j=3 <;> by_cases h4 : j=4 <;> by_cases h5 : j=5 <;>
      simp [cutS,sr,InitialEmbedding.sImage,canonicalInclusion,Srep,dCut,literalGrammar,wCertCut,tCut,bCut,GG,C,
        h0,h1,h2,h3,h4,h5,hg] <;> rfl
  rw [hn,hs,bounded_los]
  have hh : ∀ᶠ i in (U : Filter Nat), f i<2^(depth i+1) := by
    obtain ⟨k,hk⟩ := a.property
    have he := (leM_seq f _).mp (hf ▸ hk)
    exact (he.and (polynomial_below_grammar_horizon k)).mono fun i h=>h.1.trans_lt h.2
  exact (hm.and hh).mono fun i h=>by
    have hn' : natAt nr i=nEnv (Q i) (Wd i) (Rn i) 0 (Z i) (f i) := by
      funext j
      by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> by_cases h2 : j=2 <;>
        by_cases h3 : j=3 <;> by_cases h4 : j=4 <;> simp [natAt,nr,nEnv,h0,h1,h2,h3,h4]
    have hs' : strAt sr i=sEnv (DD i) (GG i) (WW i) (TT i) (BB i) (CC f g i) (g i) := by
      funext j
      by_cases h0 : j=0 <;> by_cases h1 : j=1 <;> by_cases h2 : j=2 <;>
        by_cases h3 : j=3 <;> by_cases h4 : j=4 <;> by_cases h5 : j=5 <;>
        simp [strAt,sr,sEnv,h0,h1,h2,h3,h4,h5]
    rw [hn',hs']
    exact bundle_coordinate i (f i) (g i) h.1.1 h.1.2 h.2

/-- Standard impossibility for the very same full literal bundle, with all
grammar parameters and arrays fixed and the CYK array allowed to vary. -/
theorem standard_bundle_failure (q w m e z : Nat) (D G W T B : List Bool)
    (hG : Eval stdModel (nEnv q w m e z 0) (sEnv D G W T B [] []) grammar) :
    ∃ n : Nat,∃ F : List Bool,Canon F ∧ F.length=n+1 ∧ rawBit n F ∧
      ∀ C : List Bool, ¬Eval stdModel (nEnv q w m e z n) (sEnv D G W T B C F) bundle := by
  obtain ⟨rs,hd,hR⟩ := grammar_decode hG
  obtain ⟨n,F,C,hn,hF,hC,hl,hm,hCheck,hBad⟩ :=
    ATG.GrammarLowerStandard.decoded_CYK_error G q (decide (e=1)) rs hd
  refine ⟨n,F,hF,hl,hm,fun X h=>?_⟩
  have hcyk := (cyk_standard q w m e z n D G W T B X F rs (by omega) hR).mp h.2.2.1
  have hEq := ATG.GrammarBounded.Check.unique hCheck hcyk 0 0 n
    (ATG.GrammarLowerStandard.decodeGrammar_valid _ _ _ _ hd).1 hn (Nat.le_refl _)
  have hroot : Eval stdModel (nEnv q w m e z n) (sEnv D G W T B X F) root ↔ bitAt X 0 0 n := by
    rw [root_standard]
    have hn' : n≠0 := by omega
    simp [hn',hn]
  have htarget := target_standard q w m e z n D G W T B X F
  have ha : Eval stdModel (nEnv q w m e z n) (sEnv D G W T B X F) root ↔
      Eval stdModel (nEnv q w m e z n) (sEnv D G W T B X F) target :=
    ⟨h.2.2.2.1,h.2.2.2.2⟩
  exact hBad (hEq.trans (hroot.symm.trans (ha.trans htarget)))

/-- No coordinate hypothesis is needed for the actual cut totality
statement: marker validity is an ordinary internal relation. -/
theorem cut_bundle_total_internal (a : canonicalCut.Num) (F : canonicalCut.Str)
    (hm : canonicalCut.length F=canonicalCut.add a canonicalCut.one ∧ canonicalCut.bit a F) :
    ∃ C : canonicalCut.Str, Eval canonicalCut (cutN a) (cutS C F) bundle := by
  obtain ⟨f,hf⟩ := exists_seq a.val
  obtain ⟨g,hg⟩ := Quotient.exists_rep F.val
  change ofStrings g=F.val at hg
  let p : Formula := .and (.eq (.length 0) (.add (.var 0) .one)) (.bit (.var 0) 0)
  have hn : Eval canonicalCut (fun _=>a) (fun _=>F) p := hm
  have ha := (canonical_absoluteness p (fun _=>a) (fun _=>F)).mp hn
  change Eval ambient (fun _=>a.val) (fun _=>F.val) p at ha
  rw [← hf,← hg] at ha
  change Eval ambient (Nrep fun _=>f) (Srep fun _=>g) p at ha
  have he := (bounded_los p (fun _=>f) (fun _=>g)).mp ha
  exact cut_bundle_total a F f g hf hg he

#print axioms cut_bundle_total_internal
#print axioms standard_bundle_failure
#print axioms depth_pos
#print axioms bundle_coordinate
#print axioms poly_of_bound
#print axioms q_poly
#print axioms w_poly
#print axioms rn_poly
#print axioms z_poly
#print axioms poly_length_of_bound
#print axioms dd_poly
#print axioms ww_poly
#print axioms tt_poly
#print axioms bb_poly
#print axioms cut_bundle_total
end
end ATG.GrammarBundleCut
