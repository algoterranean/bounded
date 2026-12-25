import GuardedModuloCompilerFamily

namespace ATG.GuardedModuloCompiler
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdviceSeedModel ATG.GuardedAdviceModClosure ATG.GuardedAdviceAppointment
open ATG.GuardedAdviceTerminalPullback
open PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixAcquire PaperI.PrefixRecord
open PaperI.PrefixInternal PaperI.PrefixTokens PaperI.PrefixPopulate PaperI.PrefixAssignment
open PaperI.PrefixBudget PaperI.PrefixStandard PaperI.PrefixVerifier PaperI.PrefixGeneric
open PaperI.TerminalAmbient PaperI.AppointmentFair PaperI.PrefixAssemble
open ATG.GuardedAdvicePrograms
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModSyntax ATGPaperIIIModTheory
open ATG.StandardV0
noncomputable section
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

theorem generic_chosen_table_data (M : Model) (H : Satisfies M V0.Axiom)
    (p : Formula) (hp : NoSE p=true) (d : Nat) (n : NEnv M) (s : SEnv M) :
    PopulatedTableI M (n 4) (n 5) (n 7) (n 6) d
      (expandM M (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) (n 4) s p)
      (table_acquire_v0_exists M H d p n s).choose := by
  obtain ⟨hlen,hbit⟩:=(table_acquire_v0_exists M H d p n s).choose_spec
  let K:=M.mul (M.mul (rowsI M (n 5) d) (nv M 8)) (suc M (n 7))
  have hm : TwoSorted.evalTerm M n s (.add (tableMarker (free 4) (free 5) (free 7) d 0) .one)=suc M K := by
    change V M n s 0 (succ (tableMarker (free 4) (free 5) (free 7) d))=suc M K
    simp only [tableMarker,tableRows,realRows,mval_succ,mval_plus,mval_times,mval_N,mval_spanE,val_free,Nat.zero_add,rowsI,realRowsI,K]
  refine ⟨hlen.trans hm,?_⟩
  intro j hj
  have hj' : strict M j (TwoSorted.evalTerm M n s (.add (tableMarker (free 4) (free 5) (free 7) d 0) .one)) := hlen ▸ hj
  rw [hbit j hj']
  have hh:=tableBit_semI M H d 0 p hp nativeν
    (free 5) (free 6) (free 7) (free 8) (free 0) (push j n) s
    (fun i=>nativeν_stable i 0) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _)
  have he : (fun i=>V M (push j n) s 0 (nativeν i)) =
      (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) := by
    funext i;unfold nativeν
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  rw [he] at hh
  exact hh

theorem mTable_data (M : Model) (H : Satisfies M V0.Axiom) (q : Nat) (t : M.Num) (X : M.Str) :
    let s : SEnv M:=fun _=>X
    let n:=modelArgs M q t s
    let d:=formulaDepth (modFormula q)
    PopulatedTableI M (n 4) (n 5) (n 7) (n 6) d
      (expandM M (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) (n 4) s (modFormula q))
      (mTable M H q t X) :=
  generic_chosen_table_data M H (modFormula q) (mod_noSE q) _ _ _

theorem mRaw_data (M : Model) (H : Satisfies M V0.Axiom) (q : Nat) (t : M.Num) (X : M.Str) :
    let n:=emitArgs M q t (fun _=>X)
    let Z:=mTable M H q t X
    let V:=mRaw M H q t X
    M.length V=suc M (MMarkerAddr M (n 0) (n 1)) ∧
    (∀ j,strict M j (M.length V)→(M.bit j V↔MEmitBit M (n 2) (n 0) (n 1) j Z)) := by
  dsimp only
  let n:=emitArgs M q t (fun _=>X)
  let Z:=mTable M H q t X
  let V:=mRaw M H q t X
  obtain ⟨hV,hbits⟩:=(emit_v0_exists M H n (fun _=>Z)).choose_spec
  change M.length V=TwoSorted.evalTerm M n (fun _=>Z) emitBound at hV
  have he : TwoSorted.evalTerm M n (fun _=>Z) emitBound=suc M (MMarkerAddr M (n 0) (n 1)) := by
    simp [emitBound,markerAddr,tokenCount,succ,times,N,plus,free,mul,add,one,numeral,TwoSorted.evalTerm,suc,mval_C,MMarkerAddr,MTokenCount]
    rfl
  refine ⟨hV.trans he,?_⟩
  intro j hj
  have h : strict M j (TwoSorted.evalTerm M n (fun _=>Z) emitBound) := hV ▸ hj
  exact (hbits j h).trans (emit_native_semI M (push j n) (fun _=>Z))

theorem four_env_constant {α : Type*} (n : Nat→α) (t : α)
    (h0 : n 0=t) (h1 : n 1=t) (h2 : n 2=t) (h3 : n 3=t) :
    (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3))=(fun _=>t) := by
  funext i
  by_cases hi0 : i=0
  · simp only [hi0,if_true]; exact h0
  · by_cases hi1 : i=1
    · simp only [hi0,hi1,if_false,if_true];exact h1
    · by_cases hi2 : i=2
      · simp only [hi0,hi1,hi2,if_false,if_true];exact h2
      · simp only [hi0,hi1,hi2,if_false];exact h3

theorem compiler_data_transport (M : Model) (p : Formula) (d : Nat)
    (n e : NEnv M) (ν : NEnv M) (s : SEnv M) (W B D L rows : M.Num) (Z V : M.Str)
    (h4 : n 4=W) (h5 : n 5=B) (h6 : n 6=L) (h7 : n 7=D)
    (he0 : e 0=rows) (he1 : e 1=L) (he2 : e 2=D)
    (hν : (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3))=ν)
    (hz : PopulatedTableI M (n 4) (n 5) (n 7) (n 6) d
       (expandM M (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) (n 4) s p) Z)
    (hv : M.length V=suc M (MMarkerAddr M (e 0) (e 1)) ∧
       (∀ j,strict M j (M.length V)→(M.bit j V↔MEmitBit M (e 2) (e 0) (e 1) j Z))) :
    PopulatedTableI M W B D L d (expandM M ν W s p) Z ∧
      M.length V=suc M (MMarkerAddr M rows L) ∧
      (∀ j,strict M j (M.length V)→(M.bit j V↔MEmitBit M D rows L j Z)) := by
  rw [h4,h5,h6,h7,hν] at hz
  rw [he0,he1,he2] at hv
  exact ⟨hz,hv⟩

/-- Direct compiler witness data and exact verifier equivalence on the
actual chosen table and raw output. -/
theorem mCompiler_data (M : Model) (H : Satisfies M V0.Axiom) (q : Nat) (t : M.Num) (X : M.Str) :
    let ν : NEnv M:=fun _=>t
    let p:=modFormula q
    let d:=formulaDepth p
    let W:=modWidthI M q t
    let S:=modMajorantI M q t X
    let B:=mpow M S (fanDegree p)
    let U:=commonU M W B d
    let L:=commonLen M U
    let D:=commonD M U
    let rows:=rowsI M B d
    let Z:=mTable M H q t X
    let V:=mRaw M H q t X
    PopulatedTableI M W B D L d (expandM M ν W (fun _=>X) p) Z∧
      M.length V=suc M (MMarkerAddr M rows L)∧
      (∀ j,strict M j (M.length V)→(M.bit j V↔MEmitBit M D rows L j Z)) := by
  dsimp only
  let s : SEnv M:=fun _=>X
  let n:=modelArgs M q t s
  let e:=emitArgs M q t s
  let W:=modWidthI M q t
  let S:=modMajorantI M q t X
  let B:=mpow M S (fanDegree (modFormula q))
  let d:=formulaDepth (modFormula q)
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  have hS : TwoSorted.evalTerm M (fun _=>t) s (cpS q)=S := by
    simp only [cpS,TwoSorted.evalTerm,cpNat_eval,cpW_eval,S,modMajorantI,W,modWidthI,s]
  have hW : TwoSorted.evalTerm M (fun _=>t) s (cpW q)=W := cpW_eval M q t s
  have hc:=cpEval_common M q t s
  dsimp only at hc
  rw [hS,hW] at hc
  change n 0=t ∧ n 1=t ∧ n 2=t ∧ n 3=t ∧ n 4=W ∧ n 5=B ∧ n 6=L ∧ n 7=D ∧
    e 0=rows ∧ e 1=n 6 ∧ e 2=n 7 at hc
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,he0,he1,he2⟩:=hc
  have hν:=four_env_constant n t h0 h1 h2 h3
  exact compiler_data_transport M (modFormula q) d n e (fun _=>t) s W B D L rows
    (mTable M H q t X) (mRaw M H q t X)
    h4 h5 h6 h7 he0 (he1.trans h6) (he2.trans h7) hν
    (mTable_data M H q t X) (mRaw_data M H q t X)

theorem mCompiler_correct (M : Model) (H : Satisfies M V0.Axiom) (q : Nat) (t : M.Num) (X : M.Str) :
    (∃ A : M.Str,Eval M (fun _=>t) (rawInputs M (mRaw M H q t X) A) actualRawVerifierFormula) ↔
    Holds M (fun _=>t) (fun _=>X) (MOD q) := by
  let s : SEnv M:=fun _=>X
  let F:=basic_facts M H s
  let ν : NEnv M:=fun _=>t
  let p:=modFormula q
  let d:=formulaDepth p
  let W:=modWidthI M q t
  let S:=modMajorantI M q t X
  let B:=mpow M S (fanDegree p)
  obtain ⟨hS,ht,hW,hX⟩:=modMajorant_boundsI F H s q t X
  have hw:=expandM_wellI F H s S W ν hS hW (fun _=>ht) (fun _=>hX) p
  obtain ⟨hZ,hV,hb⟩:=mCompiler_data M H q t X
  have hh:=fixed_formula_raw_bridgeI F H s p (mod_noSE q) ν W B
    (mTable M H q t X) (mRaw M H q t X) hw
    (mod_marker_forcingI F H s q ν W) hZ hV (by
      dsimp only
      intro j hj
      exact hb j (hV.symm ▸ hj))
  exact hh.trans (modFormula_Holds_MOD_I F H s q t X)

theorem standardRaw_exact (q t : Nat) (X : List Bool) :
    standardRaw q t X=modCommonCompiler q t (trim X) := by
  obtain ⟨hz,hv,hb⟩:=mCompiler_data stdCanonical std_satisfies_V0 q t (stdX X)
  exact std_mod_emitted_word_exactI q t (stdX X)
    (mTable stdCanonical std_satisfies_V0 q t (stdX X)) (mRaw stdCanonical std_satisfies_V0 q t (stdX X)) hz hv hb

def prefixFamily (G : AdviceSeed) (q : Nat) (t : (hull G).Num) : (hull G).Str :=
  mRaw (hull G) (actual_satisfies_V0 G) q t (inputStr G)

def standardFamily {B q : Nat} (x : Gen B q) (t : Nat) : List Bool :=
  standardRaw q t x.val.2

theorem prefixFamily_sat (G : AdviceSeed) (q : Nat) (t : (hull G).Num) :
    (∃ A : (hull G).Str,Eval (hull G) (fun _=>t)
       (rawInputs (hull G) (prefixFamily G q t) A) actualRawVerifierFormula) ↔ MPrefix G q t :=
  mCompiler_correct _ (actual_satisfies_V0 G) q t (inputStr G)

theorem prefixFamily_src (p L : Nat) (H : Nat→Nat) {B q : Nat}
    (x : Nat→Gen B q) (ts : Nat→List Nat) (t : (hull (seed p L H x ts)).Num) :
    (emb (seed p L H x ts)).str (prefixFamily (seed p L H x ts) q t)=
    ofStrings (fun i=>standardFamily (x i) (nr (seed p L H x ts) (nName (seed p L H x ts) t) i)) :=
  actualRaw_coordinates _ _ _

theorem actual_raw_terminal_nonexistence (p L : Nat) (H : Nat→Nat) {B q : Nat} (hq : 0<q)
    (x : Nat→Gen B q) (ts : Nat→List Nat)
    (hb : 1≤B) (hBL : B<L) (hx : ∀ i,i≤budget (x i))
    (hfail : ∀ j,∀ᶠ i in (U : Filter Nat),avoid p L H j (x i) (fun m=>(ts i).getD m 0))
    (hsel : ∀ j,∀ᶠ i in (U : Filter Nat),
      PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel
        (GuardedAdviceAppointment.evalTerm p L H j (x i) ((ts i).take (support (codeAt j)))) (standardFamily (x i) a))
        (time (x i)) ((ts i).getD (slot (fun j=>support (codeAt j)) j) 0)) :
    let G:=seed p L H x ts
    ¬∃ E : (hull G).Str, ∀ j,(hull G).le j (namedNum G (tProg B L q))→
      ∃ v,Verdict (hull G) E (prefixFamily G q j) v ∧
        (v=true↔∃ A : (hull G).Str, Eval (hull G) (fun _=>j)
          (rawInputs (hull G) (prefixFamily G q j) A) actualRawVerifierFormula) := by
  dsimp only
  rintro ⟨E,hE⟩
  exact actual_terminal_refutation p L H hq x ts standardFamily hb hBL hx hfail hsel
    (prefixFamily (seed p L H x ts) q) (prefixFamily_src p L H x ts)
    ⟨E,fun j hj=>by obtain ⟨v,hv,hc⟩:=hE j hj;exact ⟨v,hv,hc.trans (prefixFamily_sat _ _ _)⟩⟩

#print axioms generic_chosen_table_data
#print axioms mTable_data
#print axioms mRaw_data
#print axioms four_env_constant
#print axioms compiler_data_transport
#print axioms mCompiler_data
#print axioms standardRaw_exact
#print axioms mCompiler_correct
#print axioms prefixFamily_sat
#print axioms prefixFamily_src
#print axioms actual_raw_terminal_nonexistence
end
end ATG.GuardedModuloCompiler
