import GuardedAmbientHull
import CoordinateResourceModel

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.StandardV0 ATGPaperIIIModTheory ATGPaperIIIModSyntax ATG.CoordinateResourcePrograms
open FullFormula
noncomputable section
variable (G : GuardedSeed)

theorem actual_basic (p : Formula) (hp : p∈V0.basic) : UniversalTruth (hull G) p := by
  intro n s
  apply (actual_absolute G p n s).mpr
  let nr' : NR := fun j=>nr G (nName G (n j))
  let sr' : SR := fun j=>sr G (sName G (s j))
  have hn : Nrep nr'=(emb G).nImage n := by
    funext j; exact nName_den G (n j)
  have hs : Srep sr'=(emb G).sImage s := by
    funext j; exact sName_den G (s j)
  rw [←hn,←hs,bounded_los]
  apply Filter.Eventually.of_forall
  intro i
  let u : SEnv stdCanonical := fun j=>⟨sr' j i,sr_canon G (sName G (s j)) i⟩
  exact (std_absoluteness p (natAt nr' i) u).mp (std_basic p (by rwa [←exact_basic_schema]) _ _)

theorem actual_comprehension : V0.Comprehension (hull G) := by
  intro p n s b
  obtain ⟨k,hk⟩ := ATG.TwoSorted.ChoiceHull.formula_has_scope p
  let a : Fin k→HNum G := fun i=>n i
  let u : Fin k→HStr G := fun i=>s i
  let A := List.ofFn a
  let B := List.ofFn u
  let w := GProgram.comp p (nList G A) (sList G B) (nName G b)
  let z : (hull G).Str := namedStr G w (fun h=>⟨nList_allowed G A h,sList_allowed G B h,nName_allowed G b h⟩)
  have hbn := nName_den G b
  have hbval : ofSeq (nr G (nName G b))=b.val := hbn
  have hn := listNR_rep G a
  have hs := listSR_rep G u
  refine ⟨z,?_,?_⟩
  · change leM (Len (ofStrings (sr G w))) b.val
    rw [←hbval]
    apply (leM_seq _ _).mpr
    apply Filter.Eventually.of_forall
    intro i
    change (trim (ATG.BoundedSelectorEval.comp p _ _ _)).length≤nr G (nName G b) i
    exact (trim_length _).trans (by rw [ATG.BoundedSelectorEval.comp_length]; rfl)
  · intro j hj
    let jr := nr G (nName G j)
    have hjval : ofSeq jr=j.val := nName_den G j
    have hle : leM (ofSeq jr) (ofSeq (nr G (nName G b))) := by
      rw [hjval,hbval]
      exact hj.1
    have hne : ofSeq jr ≠ ofSeq (nr G (nName G b)) := by
      rw [hjval,hbval]
      intro he
      exact hj.2 (Subtype.ext he)
    have hlt : ∀ᶠ i in (U : Filter Nat), jr i<nr G (nName G b) i := by
      have h1 := (leM_seq _ _).mp hle
      have h2 := Ultrafilter.eventually_not.mpr (fun h=>hne ((seq_eq _ _).mpr h))
      exact (h1.and h2).mono fun i hh=>by omega
    have hbit : (hull G).bit j z ↔
        ∀ᶠ i in (U : Filter Nat), Eval stdModel
          (push (jr i) (natAt (listNR G A) i)) (strAt (listSR G B) i) p := by
      change Bit j.val (ofStrings (sr G w)) ↔ _
      rw [←hjval]
      change (∀ᶠ i in (U : Filter Nat), rawBit (jr i) (sr G w i)) ↔ _
      constructor
      · intro hb
        exact hb.mono fun i hi=>(ATG.CoordinateResourcePrograms.comp_word_bit p _ _ _ _).mp hi |>.2
      · intro hb
        exact (hb.and hlt).mono fun i hi=>(ATG.CoordinateResourcePrograms.comp_word_bit p _ _ _ _).mpr ⟨hi.2,hi.1⟩
    rw [hbit]
    have he := (bounded_los p (push jr (listNR G A)) (listSR G B)).symm
    have he2 : (∀ᶠ i in (U : Filter Nat), Eval stdModel
          (push (jr i) (natAt (listNR G A) i)) (strAt (listSR G B) i) p) ↔
        Eval ambient (push (ofSeq jr) (Nrep (listNR G A))) (Srep (listSR G B)) p := by
      rw [←push_rep] at he
      simpa only [push_at] using he
    rw [he2,hjval,hn,hs]
    have hc : Eval (hull G) (push j n) s p ↔
        Eval ambient (push j.val ((emb G).nImage n))
          ((emb G).sImage s) p := by
      rw [actual_absolute G,(emb G).push_image]
      rfl
    rw [hc]
    have hscope : formulaScoped (k+1) k p := ATG.TwoSorted.ChoiceHull.formula_scope_mono p (by omega) (by omega) hk
    apply formula_local p hscope
    · intro i hi
      cases i with
      | zero => rfl
      | succ i =>
        have hii : i<k := by omega
        simp [push,HullEmbedding.nImage,hii,a]
    · intro i hi
      simp [HullEmbedding.sImage,hi,u]

theorem actual_satisfies_V0 : Satisfies (hull G) V0.Axiom :=
  V0.satisfies_base _ (actual_basic G) (actual_comprehension G)

theorem actual_MOD (hmod : G.allowMod=true) (hm : 0<G.m) (n : NEnv (hull G)) (s : SEnv (hull G)) :
    Holds (hull G) n s (MOD G.m) := by
  let w := GProgram.primePrefix (nName G (n 0)) (sName G (s 0))
  let z : (hull G).Str := namedStr G w (fun h=>by rw [hmod] at h; contradiction)
  refine ⟨z,?_⟩
  apply (actual_absolute G _ _ _).mpr
  let nr' : NR := fun j=>nr G (nName G (n j))
  let sr' : SR := push (sr G w) (fun j=>sr G (sName G (s j)))
  have hn : Nrep nr' = (emb G).nImage n := by
    funext j
    exact nName_den G (n j)
  have hs : Srep sr' = (emb G).sImage (push z s) := by
    funext j
    cases j with
    | zero => rfl
    | succ j => exact sName_den G (s j)
  rw [←hn,←hs,bounded_los]
  apply Filter.Eventually.of_forall
  intro i
  apply (matrix_semantics G.m hm _ _).mpr
  change ModLocal G.m (nr G (nName G (n 0)) i) (sr G (sName G (s 0)) i) (sr G w i)
  change ModLocal G.m _ _ (primeWord G.m _ _)
  exact (modFormula_semantics G.m _ _ _ hm).mp (primeWord_correct G.m _ _ hm)


#print axioms actual_basic
#print axioms actual_comprehension
#print axioms actual_satisfies_V0
#print axioms actual_MOD
end
end ATG.GuardedResourcePrograms
