import CoordinateResourceHull

/-! Actual generated coordinate hull satisfies literal V0 and the fixed
modulus prefix axiom. Conditional opposite-modulus omission is reduced to
one precise finite-program avoidance premise. -/
namespace ATG.CoordinateResourcePrograms
open ATG.TwoSorted ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.StandardV0 ATGPaperIIIModTheory ATGPaperIIIModSyntax
open FullFormula
noncomputable section
variable (G : Seed)

theorem actual_basic (p : Formula) (hp : p∈V0.basic) :
    UniversalTruth (hull G) p := by
  intro n s
  apply (actual_absolute G p n s).mpr
  exact canonicalCut_V0_semantic.1 p (by rwa [←exact_basic_schema]) _ _

theorem comp_word_bit (p : Formula) (n : Nat→Nat) (s : Nat→List Bool) (b j : Nat) :
    rawBit j (trim (ATG.BoundedSelectorEval.comp p n s b)) ↔
      j<b ∧ Eval stdModel (push j n) s p := by
  rw [trim_bit]
  by_cases hj : j<b
  · rw [show j<b ↔ True from iff_true_intro hj,true_and]
    exact ATG.BoundedSelectorEval.comp_bit p n s b j hj
  · constructor
    · intro h
      have hl := rawBit_lt h
      rw [ATG.BoundedSelectorEval.comp_length] at hl
      exact False.elim (hj hl)
    · intro h; exact False.elim (hj h.1)

theorem actual_comprehension : V0.Comprehension (hull G) := by
  intro p n s b
  obtain ⟨k,hk⟩ := ATG.TwoSorted.ChoiceHull.formula_has_scope p
  let a : Fin k→HNum G := fun i=>n i
  let u : Fin k→HStr G := fun i=>s i
  let A := List.ofFn a
  let B := List.ofFn u
  let w := Program.comp p (nList G A) (sList G B) (nName G b)
  let z : (hull G).Str := ⟨sDen G w,w,rfl⟩
  have hbn := congrArg Subtype.val (nName_den G b)
  have hbval : ofSeq (nr G (nName G b))=b.val.val := hbn
  have hn := listNR_rep G a
  have hs := listSR_rep G u
  refine ⟨z,?_,?_⟩
  · change leM (Len (ofStrings (sr G w))) b.val.val
    rw [←hbval]
    apply (leM_seq _ _).mpr
    apply Filter.Eventually.of_forall
    intro i
    change (trim (ATG.BoundedSelectorEval.comp p _ _ _)).length≤nr G (nName G b) i
    exact (trim_length _).trans (by rw [ATG.BoundedSelectorEval.comp_length]; rfl)
  · intro j hj
    let jr := nr G (nName G j)
    have hjval : ofSeq jr=j.val.val := congrArg Subtype.val (nName_den G j)
    have hle : leM (ofSeq jr) (ofSeq (nr G (nName G b))) := by
      rw [hjval,hbval]
      exact hj.1
    have hne : ofSeq jr ≠ ofSeq (nr G (nName G b)) := by
      rw [hjval,hbval]
      intro he
      exact hj.2 (Subtype.ext (Subtype.ext he))
    have hlt : ∀ᶠ i in (U : Filter Nat), jr i<nr G (nName G b) i := by
      have h1 := (leM_seq _ _).mp hle
      have h2 := Ultrafilter.eventually_not.mpr (fun h=>hne ((seq_eq _ _).mpr h))
      exact (h1.and h2).mono fun i hh=>by omega
    have hbit : (hull G).bit j z ↔
        ∀ᶠ i in (U : Filter Nat), Eval stdModel
          (push (jr i) (natAt (listNR G A) i)) (strAt (listSR G B) i) p := by
      change Bit j.val.val (ofStrings (sr G w)) ↔ _
      rw [←hjval]
      change (∀ᶠ i in (U : Filter Nat), rawBit (jr i) (sr G w i)) ↔ _
      constructor
      · intro hb
        exact hb.mono fun i hi=>(comp_word_bit p _ _ _ _).mp hi |>.2
      · intro hb
        exact (hb.and hlt).mono fun i hi=>(comp_word_bit p _ _ _ _).mpr ⟨hi.2,hi.1⟩
    rw [hbit]
    have he := (bounded_los p (push jr (listNR G A)) (listSR G B)).symm
    have he2 : (∀ᶠ i in (U : Filter Nat), Eval stdModel
          (push (jr i) (natAt (listNR G A) i)) (strAt (listSR G B) i) p) ↔
        Eval ambient (push (ofSeq jr) (Nrep (listNR G A))) (Srep (listSR G B)) p := by
      rw [←push_rep] at he
      simpa only [push_at] using he
    rw [he2,hjval,hn,hs]
    have hc : Eval (hull G) (push j n) s p ↔
        Eval ambient (push j.val.val (canonicalInclusion.nImage ((emb G).nImage n)))
          (canonicalInclusion.sImage ((emb G).sImage s)) p := by
      rw [actual_absolute G,canonical_absoluteness,(emb G).push_image,canonicalInclusion.push_image]
      rfl
    rw [hc]
    have hscope : formulaScoped (k+1) k p := ATG.TwoSorted.ChoiceHull.formula_scope_mono p (by omega) (by omega) hk
    apply formula_local p hscope
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        have hii : i<k := by omega
        simp [push,InitialEmbedding.nImage,HullEmbedding.nImage,hii,a]
    · intro i hi
      simp [InitialEmbedding.sImage,HullEmbedding.sImage,hi,u]

theorem actual_satisfies_V0 : Satisfies (hull G) V0.Axiom :=
  V0.satisfies_base _ (actual_basic G) (actual_comprehension G)

theorem actual_MOD (hm : 0<G.m) (n : NEnv (hull G)) (s : SEnv (hull G)) :
    Holds (hull G) n s (MOD G.m) := by
  let w := Program.primePrefix (nName G (n 0)) (sName G (s 0))
  let z : (hull G).Str := ⟨sDen G w,w,rfl⟩
  refine ⟨z,?_⟩
  apply (actual_absolute G _ _ _).mpr
  apply (canonical_absoluteness _ _ _).mpr
  let nr' : NR := fun j=>nr G (nName G (n j))
  let sr' : SR := push (sr G w) (fun j=>sr G (sName G (s j)))
  have hn : Nrep nr' = canonicalInclusion.nImage ((emb G).nImage n) := by
    funext j
    exact congrArg Subtype.val (nName_den G (n j))
  have hs : Srep sr' = canonicalInclusion.sImage ((emb G).sImage (push z s)) := by
    funext j
    cases j with
    | zero => rfl
    | succ j => exact congrArg Subtype.val (sName_den G (s j))
  rw [←hn,←hs,bounded_los]
  apply Filter.Eventually.of_forall
  intro i
  apply (matrix_semantics G.m hm _ _).mpr
  change ModLocal G.m (nr G (nName G (n 0)) i) (sr G (sName G (s 0)) i) (sr G w i)
  change ModLocal G.m _ _ (primeWord G.m _ _)
  exact (modFormula_semantics G.m _ _ _ hm).mp (primeWord_correct G.m _ _ hm)

def ModTheory (m : Nat) (p : FullFormula) : Prop := V0.Axiom p ∨ p=MOD m

theorem actual_satisfies_mod (hm : 0<G.m) : Satisfies (hull G) (ModTheory G.m) := by
  intro p hp n s
  rcases hp with h | rfl
  · exact actual_satisfies_V0 G p h n s
  · exact actual_MOD G hm n s

/-- Precise remaining external finite-portfolio omission condition; the
input is fixed and each failure quantifies an actual literal program. -/
theorem actual_omit_mod (q : Nat) (hq : 0<q)
    (hfail : ∀ t : Program, ∀ᶠ i in (U : Filter Nat),
      ¬ ModLocal q (i+2) (trim (G.input i)) (sr G t i)) :
    ¬ Holds (hull G) (fun _=>baseNum G) (fun _=>inputStr G) (MOD q) := by
  rintro ⟨z,hz⟩
  let t := sName G z
  have ht := congrArg Subtype.val (sName_den G z)
  have hh := (actual_absolute G _ _ _).mp hz
  have he := (canonical_absoluteness _ _ _).mp hh
  let nr' : NR := fun _ i=>i+2
  let sr' : SR := push (sr G t) (fun _ i=>trim (G.input i))
  have hn : Nrep nr'=canonicalInclusion.nImage ((emb G).nImage (fun _=>baseNum G)) := rfl
  have hs : Srep sr'=canonicalInclusion.sImage ((emb G).sImage (push z (fun _=>inputStr G))) := by
    funext j
    cases j with
    | zero => exact ht
    | succ j => rfl
  rw [←hn,←hs,bounded_los] at he
  have hh' : ∀ᶠ i in (U : Filter Nat),ModLocal q (i+2) (trim (G.input i)) (sr G t i) :=
    he.mono fun i hi=>(matrix_semantics q hq _ _).mp hi
  exact (Ultrafilter.eventually_not (f:=U)).mp (hfail t) hh'

#print axioms actual_basic
#print axioms comp_word_bit
#print axioms actual_comprehension
#print axioms actual_satisfies_V0
#print axioms actual_MOD
#print axioms actual_satisfies_mod
#print axioms actual_omit_mod
end
end ATG.CoordinateResourcePrograms

namespace ATG.CoordinateResourcePrograms
open ATG.TwoSorted ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.StandardV0 ATGPaperIIIModTheory ATGPaperIIIModSyntax
open FullFormula
noncomputable section

def programAt (j : Nat) : Program := (Encodable.decode (α:=Program) j).getD .empty

theorem programAt_complete (t : Program) : programAt (Encodable.encode t)=t := by
  simp [programAt,Encodable.encodek]

/-- Finite portfolio omission at ordinary inputs. A proof of actual
constant-depth polynomial-size mod-m program compilation plus MOD_q circuit
lower bounds will discharge this exact premise, not a generic oracle. -/
def FiniteAvoidance (m q : Nat) : Prop :=
  ∀ k, ∀ᶠ i in (U : Filter Nat),
    ∃ X : List Bool, X.length ≤ i + 2 ∧ ∀ j<k,
      ¬ ModLocal q (i+2) (trim X) (getS (run m i X (programAt j)))

theorem actual_seed_of_avoidance (m q : Nat) (h : FiniteAvoidance m q) :
    ∃ G : Seed, G.m=m ∧ ∀ t : Program, ∀ᶠ i in (U : Filter Nat),
      ¬ ModLocal q (i+2) (trim (G.input i)) (sr G t i) := by
  classical
  let R (j i : Nat) (X : List Bool) :=
    X.length ≤ i + 2 ∧ ¬ ModLocal q (i+2) (trim X) (getS (run m i X (programAt j)))
  have h' : ∀ k, ∀ᶠ i in (U : Filter Nat), ∃ X,∀ j<k,R j i X := by
    intro k
    exact (h k).mono fun i hi=>⟨Classical.choose hi,fun j hj=>
      ⟨(Classical.choose_spec hi).1,(Classical.choose_spec hi).2 j hj⟩⟩
  obtain ⟨X,hX⟩ := ATG.CoordinateSelector.common_avoidance R h'
  let Y (i : Nat) := if (X i).length ≤ i + 2 then X i else []
  let G : Seed := ⟨m,Y,fun i=>by unfold Y; split <;> simp_all⟩
  refine ⟨G,rfl,fun t=>?_⟩
  apply (hX (Encodable.encode t)).mono
  intro i hi
  have hY : Y i=X i := if_pos hi.1
  change ¬ ModLocal q (i+2) (trim (Y i)) (getS (run m i (Y i) t))
  rw [hY,←programAt_complete t]
  exact hi.2

theorem opposite_mod_independence_of_avoidance (m q : Nat) (hm : 0<m) (hq : 0<q)
    (h : FiniteAvoidance m q) :
    ¬ Provable (ModTheory m) (MOD q) ∧ ¬ Provable (ModTheory m) (.not (MOD q)) := by
  obtain ⟨G,hG,hfail⟩ := actual_seed_of_avoidance m q h
  constructor
  · have hmodel : Satisfies (hull G) (ModTheory m) := by
      rw [←hG]
      exact actual_satisfies_mod G (by rwa [hG])
    exact countermodel_nonproof _ hmodel (fun _=>baseNum G) (fun _=>inputStr G)
      (actual_omit_mod G q hq hfail)
  · have hmodel : Satisfies stdCanonical (ModTheory m) := by
      intro p hp n s
      rcases hp with hp | rfl
      · exact std_satisfies_V0 p hp n s
      · exact std_MOD_holds m hm n s
    exact countermodel_nonproof _ hmodel (fun _=>stdCanonical.zero) (fun _=>⟨[],Or.inl rfl⟩)
      (fun hh=>hh (std_MOD_holds q hq _ _))

#print axioms programAt_complete
#print axioms actual_seed_of_avoidance
#print axioms opposite_mod_independence_of_avoidance
end
end ATG.CoordinateResourcePrograms
