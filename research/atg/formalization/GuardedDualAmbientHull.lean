import GuardedDualPrograms
import CoordinateSelector
import ChoiceHull
import StandardV0

/-! Actual named ambient hull for dual independently guarded prime operations. -/
namespace ATG.GuardedDualPrograms
open ATG.TwoSorted ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings Filter
open ATG.StandardV0 ATG.CoordinateResourcePrograms ATGPaperIIIModTheory
noncomputable section

structure DualSeed where
  P : DualParams
  host : Nat→Nat
  input : Nat→List Bool
  bounded : ∀ i,(input i).length≤host i+2

variable (G : DualSeed)

def Allowed (_G : DualSeed) (_t : DProgram) : Prop := True

def execute (t : DProgram) (i : Nat) := runD G.P (G.host i) (G.input i) t
def nr (t : DProgram) (i : Nat) := getN (execute G t i)
def sr (t : DProgram) (i : Nat) := getS (execute G t i)

theorem all_host_bound (t : DProgram) : ∃ e,∀ i,Bound ((G.host i+2)^e) (execute G t i) := by
  obtain ⟨e,he⟩ := run_polynomialD G.P t
  exact ⟨e,fun i=>he (G.host i) (G.input i) (G.bounded i)⟩

theorem sr_canon (t : DProgram) (i : Nat) : Canon (sr G t i) :=
  (bound_getS (run_boundD G.P (G.host i) _ (G.bounded i) t)).1

def nDen (t : DProgram) : ambient.Num := ofSeq (nr G t)
def sDen (t : DProgram) : ambient.Str := ofStrings (sr G t)

def HNum := {x : ambient.Num // ∃ t : DProgram,Allowed G t ∧ nDen G t=x}
def HStr := {x : ambient.Str // ∃ t : DProgram,Allowed G t ∧ sDen G t=x}
def nName (x : HNum G) : DProgram := Classical.choose x.property
def sName (x : HStr G) : DProgram := Classical.choose x.property
theorem nName_den (x : HNum G) : nDen G (nName G x)=x.val := (Classical.choose_spec x.property).2
theorem sName_den (x : HStr G) : sDen G (sName G x)=x.val := (Classical.choose_spec x.property).2
theorem nName_allowed (x : HNum G) : Allowed G (nName G x) := (Classical.choose_spec x.property).1
theorem sName_allowed (x : HStr G) : Allowed G (sName G x) := (Classical.choose_spec x.property).1

theorem nDen_zero : nDen G .zero=ambient.zero := rfl
theorem nDen_one : nDen G .one=ambient.one := rfl
theorem nDen_add (a b : DProgram) :
    nDen G (.add a b)=ambient.add (nDen G a) (nDen G b) := by
  change ofSeq _ = addM (ofSeq _) (ofSeq _)
  rw [addM_seq]
  rfl
theorem nDen_mul (a b : DProgram) :
    nDen G (.mul a b)=ambient.mul (nDen G a) (nDen G b) := by
  change ofSeq _ = mulM (ofSeq _) (ofSeq _)
  rw [mulM_seq]
  rfl
theorem nDen_len (a : DProgram) : nDen G (.len a)=ambient.length (sDen G a) := rfl

def namedNum (t : DProgram) (h : Allowed G t) : HNum G := ⟨nDen G t,t,h,rfl⟩
def namedStr (t : DProgram) (h : Allowed G t) : HStr G := ⟨sDen G t,t,h,rfl⟩

def hull : Model where
  Num := HNum G
  Str := HStr G
  zero := ⟨ambient.zero,.zero,trivial,nDen_zero G⟩
  one := ⟨ambient.one,.one,trivial,nDen_one G⟩
  add a b := ⟨ambient.add a.val b.val,.add (nName G a) (nName G b),
    trivial,by rw [nDen_add,nName_den,nName_den]⟩
  mul a b := ⟨ambient.mul a.val b.val,.mul (nName G a) (nName G b),
    trivial,by rw [nDen_mul,nName_den,nName_den]⟩
  length a := ⟨ambient.length a.val,.len (sName G a),trivial,
    by rw [nDen_len,sName_den]⟩
  le a b := ambient.le a.val b.val
  bit a b := ambient.bit a.val b.val

def emb : HullEmbedding (hull G) ambient where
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

def defaultStr : (hull G).Str := namedStr G .empty (trivial)
def baseNum : (hull G).Num := namedNum G .base (trivial)
def inputStr : (hull G).Str := namedStr G .input (trivial)

def leftStr : (hull G).Str := namedStr G .leftInput trivial
def rightStr : (hull G).Str := namedStr G .rightInput trivial
def leftNum : (hull G).Num := namedNum G .leftSize trivial
def rightNum : (hull G).Num := namedNum G .rightSize trivial

def nList : List (HNum G)→DProgram
  | []=>.nilN
  | x::xs=>.consN (nName G x) (nList xs)
def sList : List (HStr G)→DProgram
  | []=>.nilS
  | x::xs=>.consS (sName G x) (sList xs)

theorem nList_allowed (A : List (HNum G)) : Allowed G (nList G A) := trivial
theorem sList_allowed (A : List (HStr G)) : Allowed G (sList G A) := trivial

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
      (emb G).nImage (fun j=>if hj : j<k then a ⟨j,hj⟩ else (hull G).zero) := by
  funext j
  by_cases hj : j<k
  · have he : listNR G (List.ofFn a) j = nr G (nName G (a ⟨j,hj⟩)) := by
      funext i
      simp [listNR,numEnv,nList_run,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_ofFn,hj]
    rw [Nrep,he]
    simpa [HullEmbedding.nImage,emb,hj,nDen] using nName_den G (a ⟨j,hj⟩)
  · have he : listNR G (List.ofFn a) j = fun _=>0 := by
      funext i
      simp [listNR,numEnv,nList_run,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_ofFn,hj]
    rw [Nrep,he]
    simp [HullEmbedding.nImage,emb,hj,hull,ambient,standard]

theorem listSR_rep {k : Nat} (a : Fin k→HStr G) :
    Srep (listSR G (List.ofFn a)) =
      (emb G).sImage (fun j=>if hj : j<k then a ⟨j,hj⟩ else defaultStr G) := by
  funext j
  by_cases hj : j<k
  · have he : listSR G (List.ofFn a) j = sr G (sName G (a ⟨j,hj⟩)) := by
      funext i
      simp [listSR,strEnv,sList_run,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_ofFn,hj]
    rw [Srep,he]
    simpa [HullEmbedding.sImage,emb,hj,sDen] using sName_den G (a ⟨j,hj⟩)
  · have he : listSR G (List.ofFn a) j = fun _=>[] := by
      funext i
      simp [listSR,strEnv,sList_run,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_ofFn,hj]
    rw [Srep,he]
    simp [HullEmbedding.sImage,emb,hj,defaultStr,namedStr,sDen]
    rfl

theorem actual_selector_closed : (emb G).FiniteSelectorClosed (defaultStr G) := by
  intro t p k l hs a b
  dsimp only
  intro h
  let A := List.ofFn a
  let B := List.ofFn b
  let nv : NEnv (hull G) := fun i=>if hi : i<k then a ⟨i,hi⟩ else (hull G).zero
  let sv : SEnv (hull G) := fun i=>if hi : i<l then b ⟨i,hi⟩ else defaultStr G
  let w := DProgram.select t p (nList G A) (sList G B)
  let z : (hull G).Num := namedNum G w trivial
  have hn := listNR_rep G a
  have hs := listSR_rep G b
  rw [←hn,←hs] at h
  have hh := ATG.CoordinateSelector.selected_witness t p (listNR G A) (listSR G B) h
  have he : ofSeq (ATG.CoordinateSelector.selectedSeq t p (listNR G A) (listSR G B))=nDen G w := rfl
  rw [he,hn,hs] at hh
  refine ⟨z,?_,?_⟩
  · exact hh.1
  · exact hh.2

theorem actual_absolute (p : Formula) (n : NEnv (hull G)) (s : SEnv (hull G)) :
    Eval (hull G) n s p ↔ Eval ambient ((emb G).nImage n) ((emb G).sImage s) p := by
  obtain ⟨k,hk⟩ := ATG.TwoSorted.ChoiceHull.formula_has_scope p
  exact (emb G).bounded_absoluteness ((emb G).finite_selector_suffices _ (actual_selector_closed G)) p hk n s

#print axioms actual_selector_closed
#print axioms actual_absolute
end
end ATG.GuardedDualPrograms
