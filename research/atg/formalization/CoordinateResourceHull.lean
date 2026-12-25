import CoordinateResourcePrograms
import ChoiceHull
import StandardV0

/-! Actual coordinate-program hull, with deterministic standard selectors
rather than unexplained external classical choices. Every represented
object is the coordinate denotation of a finite program. -/
namespace ATG.CoordinateResourcePrograms
open ATG.TwoSorted ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.StandardV0 ATGPaperIIIModTheory
open FullFormula
noncomputable section

structure Seed where
  m : Nat
  input : Nat→List Bool
  bounded : ∀ (i : Nat), (input i).length ≤ i + 2

variable (G : Seed)
def execute (t : Program) (i : Nat) := run G.m i (G.input i) t
def nr (t : Program) (i : Nat) := getN (execute G t i)
def sr (t : Program) (i : Nat) := getS (execute G t i)

theorem nr_poly (t : Program) : Poly (ofSeq (nr G t)) := by
  obtain ⟨e,he⟩ := run_polynomial G.m t
  refine ⟨e,(leM_seq _ _).mpr (Filter.Eventually.of_forall fun i=>?_ )⟩
  exact bound_getN (he i (G.input i) (G.bounded i))

theorem sr_canon (t : Program) : CanonS (ofStrings (sr G t)) := by
  apply (canonS_rep _).mpr
  exact Filter.Eventually.of_forall fun i=>(bound_getS (run_bound G.m i _ (G.bounded i) t)).1

theorem sr_poly (t : Program) : Poly (Len (ofStrings (sr G t))) := by
  obtain ⟨e,he⟩ := run_polynomial G.m t
  refine ⟨e,(leM_seq _ _).mpr (Filter.Eventually.of_forall fun i=>?_ )⟩
  exact (bound_getS (he i (G.input i) (G.bounded i))).2

def nDen (t : Program) : canonicalCut.Num := ⟨ofSeq (nr G t),nr_poly G t⟩
def sDen (t : Program) : canonicalCut.Str := ⟨ofStrings (sr G t),sr_canon G t,sr_poly G t⟩
def HNum := {x : canonicalCut.Num // ∃ t : Program,nDen G t=x}
def HStr := {x : canonicalCut.Str // ∃ t : Program,sDen G t=x}
def nName (x : HNum G) : Program := Classical.choose x.property
def sName (x : HStr G) : Program := Classical.choose x.property
theorem nName_den (x : HNum G) : nDen G (nName G x)=x.val := Classical.choose_spec x.property
theorem sName_den (x : HStr G) : sDen G (sName G x)=x.val := Classical.choose_spec x.property

theorem nDen_zero : nDen G .zero=canonicalCut.zero := by apply Subtype.ext; rfl
theorem nDen_one : nDen G .one=canonicalCut.one := by apply Subtype.ext; rfl
theorem nDen_add (a b : Program) :
    nDen G (.add a b)=canonicalCut.add (nDen G a) (nDen G b) := by
  apply Subtype.ext
  change ofSeq _ = addM (ofSeq _) (ofSeq _)
  rw [addM_seq]
  rfl
theorem nDen_mul (a b : Program) :
    nDen G (.mul a b)=canonicalCut.mul (nDen G a) (nDen G b) := by
  apply Subtype.ext
  change ofSeq _ = mulM (ofSeq _) (ofSeq _)
  rw [mulM_seq]
  rfl
theorem nDen_len (a : Program) : nDen G (.len a)=canonicalCut.length (sDen G a) := by
  apply Subtype.ext
  rfl

def hull : Model where
  Num := HNum G
  Str := HStr G
  zero := ⟨canonicalCut.zero,.zero,nDen_zero G⟩
  one := ⟨canonicalCut.one,.one,nDen_one G⟩
  add a b := ⟨canonicalCut.add a.val b.val,.add (nName G a) (nName G b),by
    rw [nDen_add,nName_den,nName_den]⟩
  mul a b := ⟨canonicalCut.mul a.val b.val,.mul (nName G a) (nName G b),by
    rw [nDen_mul,nName_den,nName_den]⟩
  length a := ⟨canonicalCut.length a.val,.len (sName G a),by rw [nDen_len,sName_den]⟩
  le a b := canonicalCut.le a.val b.val
  bit a b := canonicalCut.bit a.val b.val

def emb : HullEmbedding (hull G) canonicalCut where
  num := Subtype.val
  str := Subtype.val
  num_injective := fun {_ _} h=>Subtype.ext h
  str_injective := fun {_ _} h=>Subtype.ext h
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_length _ := rfl
  map_le := fun _ _=>Iff.rfl
  map_bit := fun _ _=>Iff.rfl

def defaultStr : (hull G).Str := ⟨sDen G .empty,.empty,rfl⟩
def baseNum : (hull G).Num := ⟨nDen G .base,.base,rfl⟩
def inputStr : (hull G).Str := ⟨sDen G .input,.input,rfl⟩

def nList : List (HNum G)→Program
  | []=>.nilN
  | x::xs=>.consN (nName G x) (nList xs)
def sList : List (HStr G)→Program
  | []=>.nilS
  | x::xs=>.consS (sName G x) (sList xs)

theorem nList_run (A : List (HNum G)) (i : Nat) :
    getNS (execute G (nList G A) i)=A.map (fun x=>nr G (nName G x) i) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change nr G (nName G a) i :: getNS (execute G (nList G A) i) = _
    rw [ih]
    rfl
theorem sList_run (A : List (HStr G)) (i : Nat) :
    getSS (execute G (sList G A) i)=A.map (fun x=>sr G (sName G x) i) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change sr G (sName G a) i :: getSS (execute G (sList G A) i) = _
    rw [ih]
    rfl

def listNR (A : List (HNum G)) : NR := fun j i=>numEnv (execute G (nList G A) i) j
def listSR (A : List (HStr G)) : SR := fun j i=>strEnv (execute G (sList G A) i) j

theorem listNR_rep {k : Nat} (a : Fin k→HNum G) :
    Nrep (listNR G (List.ofFn a)) =
      canonicalInclusion.nImage ((emb G).nImage (fun j=>if hj : j<k then a ⟨j,hj⟩ else (hull G).zero)) := by
  funext j
  by_cases hj : j<k
  · have he : listNR G (List.ofFn a) j = nr G (nName G (a ⟨j,hj⟩)) := by
      funext i
      simp [listNR,numEnv,nList_run,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_ofFn,hj]
    rw [Nrep,he]
    have hn := congrArg Subtype.val (nName_den G (a ⟨j,hj⟩))
    simpa [canonicalInclusion,InitialEmbedding.nImage,HullEmbedding.nImage,emb,hj,nDen] using hn
  · have he : listNR G (List.ofFn a) j = fun _=>0 := by
      funext i
      simp [listNR,numEnv,nList_run,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_ofFn,hj]
    rw [Nrep,he]
    simp [canonicalInclusion,InitialEmbedding.nImage,HullEmbedding.nImage,emb,hj,hull,canonicalCut,standard]

theorem listSR_rep {k : Nat} (a : Fin k→HStr G) :
    Srep (listSR G (List.ofFn a)) =
      canonicalInclusion.sImage ((emb G).sImage (fun j=>if hj : j<k then a ⟨j,hj⟩ else defaultStr G)) := by
  funext j
  by_cases hj : j<k
  · have he : listSR G (List.ofFn a) j = sr G (sName G (a ⟨j,hj⟩)) := by
      funext i
      simp [listSR,strEnv,sList_run,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_ofFn,hj]
    rw [Srep,he]
    have hs := congrArg Subtype.val (sName_den G (a ⟨j,hj⟩))
    simpa [canonicalInclusion,InitialEmbedding.sImage,HullEmbedding.sImage,emb,hj,sDen] using hs
  · have he : listSR G (List.ofFn a) j = fun _=>[] := by
      funext i
      simp [listSR,strEnv,sList_run,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_ofFn,hj]
    rw [Srep,he]
    simp [canonicalInclusion,InitialEmbedding.sImage,HullEmbedding.sImage,emb,hj,defaultStr,sDen]
    rfl

theorem actual_selector_closed : (emb G).FiniteSelectorClosed (defaultStr G) := by
  intro t p k l hs a b
  dsimp only
  intro h
  let A := List.ofFn a
  let B := List.ofFn b
  let nv : NEnv (hull G) := fun i=>if hi : i<k then a ⟨i,hi⟩ else (hull G).zero
  let sv : SEnv (hull G) := fun i=>if hi : i<l then b ⟨i,hi⟩ else defaultStr G
  let w := Program.select t p (nList G A) (sList G B)
  let z : (hull G).Num := ⟨nDen G w,w,rfl⟩
  have hn := listNR_rep G a
  have hs := listSR_rep G b
  have hw := (canonical_absoluteness (.someLE t p) _ _).mp h
  rw [←hn,←hs] at hw
  have hh := ATG.CoordinateSelector.selected_witness t p (listNR G A) (listSR G B) hw
  have he : ofSeq (ATG.CoordinateSelector.selectedSeq t p (listNR G A) (listSR G B))=(nDen G w).val := rfl
  rw [he,hn,hs] at hh
  refine ⟨z,?_,?_⟩
  · change leM (nDen G w).val (evalTerm canonicalCut ((emb G).nImage nv) ((emb G).sImage sv) t).val
    change leM (nDen G w).val (canonicalInclusion.num (evalTerm canonicalCut ((emb G).nImage nv) ((emb G).sImage sv) t))
    rw [canonicalInclusion.term_preservation]
    exact hh.1
  · apply (canonical_absoluteness p _ _).mpr
    rw [canonicalInclusion.push_image]
    exact hh.2

theorem actual_absolute (p : Formula) (n : NEnv (hull G)) (s : SEnv (hull G)) :
    Eval (hull G) n s p ↔ Eval canonicalCut ((emb G).nImage n) ((emb G).sImage s) p := by
  obtain ⟨k,hk⟩ := ATG.TwoSorted.ChoiceHull.formula_has_scope p
  exact (emb G).bounded_absoluteness ((emb G).finite_selector_suffices _ (actual_selector_closed G)) p hk n s

#print axioms nr_poly
#print axioms sr_canon
#print axioms sr_poly
#print axioms nName_den
#print axioms sName_den
#print axioms nDen_zero
#print axioms nDen_one
#print axioms nDen_add
#print axioms nDen_mul
#print axioms nDen_len
#print axioms nList_run
#print axioms sList_run
#print axioms listNR_rep
#print axioms listSR_rep
#print axioms actual_selector_closed
#print axioms actual_absolute
end
end ATG.CoordinateResourcePrograms
