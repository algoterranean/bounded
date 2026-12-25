import PaperIVBalancedChartWord1080
import StandardV0

/-! A literal old-language vector/rank witness on the actual marked
coefficient serialization of the final packed finite source. This
does not claim that the entire source allocation/serialization has
yet been internalized in V0. -/
namespace ATG.PaperIVBalanced1080
open PaperIVBalanced1079 PaperIVBalanced1078 PaperIVBalanced1077
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATG.StandardV0 ATG.CanonicalStrings ATG.NonstandardStrings

theorem inputWellFormed_std {n m : Nat} (R : System (Fin (n+1)) m) (Z : List Bool) :
    Eval listModel (env n m) (strings (coefficientWord R) Z) inputWellFormed := by
  simp only [inputWellFormed,slotWellFormed,coefficient,dim,all,free,bit,eq,le,lt,imp,
    PaperI.NativeFormula.and,add,mul,one,zero,succ,numeral,Eval,evalTerm,push,evalNatTerm_generic,
    env,strings,listModel,if_true,if_false,Nat.one_ne_zero]
  intro k hk hkn slot hslot i hi j hj i' hi' j' hj' H
  change k≤m at hk
  change slot≤2 at hslot
  change i≤n at hi
  change j≤n at hj
  change i'≤n at hi'
  change j'≤n at hj'
  let K : Fin m := ⟨k,by omega⟩
  let T : Fin 3 := ⟨slot,by omega⟩
  let A : Fin (n+1) := ⟨i,by omega⟩
  let B : Fin (n+1) := ⟨j,by omega⟩
  let A' : Fin (n+1) := ⟨i',by omega⟩
  let B' : Fin (n+1) := ⟨j',by omega⟩
  have h1 : (coefficientWord R).getD (code (n+1) K.val T.val A.val B.val) false=true := by
    simpa [code,K,T,A,B,Nat.mul_comm k 3] using H.1
  have h2 : (coefficientWord R).getD (code (n+1) K.val T.val A'.val B'.val) false=true := by
    simpa [code,K,T,A',B',Nat.mul_comm k 3] using H.2
  have hh := (coefficientWord_exact R K T A B).mp h1
  have hh' := (coefficientWord_exact R K T A' B').mp h2
  obtain ⟨he1,he2⟩:=Prod.mk.inj (Option.some.inj (hh.symm.trans hh'))
  exact ⟨congrArg Fin.val he1,congrArg Fin.val he2⟩

theorem vectorSpec_std {n m : Nat} (R : System (Fin (n+1)) m) (z : Fin (n+1)→Bool)
    (hz : SourcePoint R z) (hchart : z 0=true) :
    Eval listModel (env n m) (strings (coefficientWord R) (vectorWord z)) vectorSpec := by
  refine ⟨inputWellFormed_std R _,?_,(checks_std R z).mpr hz.1⟩
  apply (vectorLayout_semantics _ _ _).mpr
  change (vectorWord z).length≤n+2 ∧ (vectorWord z).getD (n+1) false=true ∧
    (vectorWord z).getD 0 false=true
  exact ⟨by simp [vectorWord],vectorWord_marker z,(vectorWord_exact z 0).trans hchart⟩

theorem listModel_eq_std : listModel=stdModel := rfl

def canonWord (x : List Bool) : stdCanonical.Str := ⟨trim x,trim_canon x⟩

theorem vectorWord_canon {d : Nat} (z : Fin d→Bool) : Canon (vectorWord z) := by
  right
  rw [List.getLast?_eq_getElem?]
  simp [vectorWord,List.getElem?_append_right]

theorem coefficientWord_canon {d m : Nat} (R : System (Fin d) m) : Canon (coefficientWord R) := by
  right
  rw [List.getLast?_eq_getElem?]
  have hm:=coefficientWord_marker R
  unfold List.getD at hm
  have hlen:=coefficientWord_length R
  rw [hlen,show total d m+1-1=total d m by omega]
  cases he : (coefficientWord R)[total d m]? with
  | none=>simp [he] at hm
  | some v=>simp [he] at hm; simp [hm]

theorem literal_rank_exists_standard {n m : Nat} (R : System (Fin (n+1)) m) (z : Fin (n+1)→Bool)
    (hz : SourcePoint R z) (hchart : z 0=true) :
    Holds stdCanonical (fun i=>if i=0 then n else m)
      (fun _=>canonWord (coefficientWord R)) rankOnly := by
  let I:=canonWord (coefficientWord R)
  let Z:=canonWord (vectorWord z)
  let ne : NEnv stdCanonical := fun i=>if i=0 then n else m
  let se : SEnv stdCanonical := fun _=>I
  apply (rankOnly_iff_vectorOnly stdCanonical std_satisfies_V0 ne se).mpr
  refine ⟨Z,?_⟩
  change Eval stdCanonical ne (push Z se) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) vectorSpec)
  rw [eval_subBound]
  have henv : subSEnv stdCanonical (push Z se) (fun i=>if i=0 then 1 else 0)=
      fun i=>if i=0 then I else Z := by
    funext i; by_cases h:i=0 <;> simp [subSEnv,push,se,h]
  rw [henv,std_absoluteness]
  have hN : stdInclusion.nImage ne=env n m:=rfl
  have hS : stdInclusion.sImage (fun i=>if i=0 then I else Z)=strings (coefficientWord R) (vectorWord z) := by
    funext i; by_cases h:i=0 <;>
      simp [stdInclusion,InitialEmbedding.sImage,I,Z,strings,h,canonWord,
        trim_of_canon _ (coefficientWord_canon R),trim_of_canon _ (vectorWord_canon z)]
  change Eval stdModel (stdInclusion.nImage ne) _ vectorSpec
  rw [hN,hS]
  exact vectorSpec_std R z hz hchart

theorem literal_rank_exists_positive {d m : Nat} (R : System (Fin d) m)
    (z : Fin d→Bool) (hd : 0<d) (hz : SourcePoint R z) (hc : z ⟨0,hd⟩=true) :
    Holds stdCanonical (fun i=>if i=0 then d-1 else m)
      (fun _=>canonWord (coefficientWord R)) rankOnly := by
  cases d with
  | zero=>omega
  | succ n=>exact literal_rank_exists_standard R z hz hc

theorem loc_literal_totality {n k l w : Nat} (L : LOC n k l w) :
    Holds stdCanonical
      (fun i=>if i=0 then (coordinateList L.system).length-1
        else (PaperIVBalanced1078.canonicalRows L.system).length)
      (fun _=>canonWord (coefficientWord L.packed)) rankOnly := by
  obtain ⟨s,hs⟩:=SparsePLSPoint.finite_fixed_exists L.next (fun u=>unsignedValue (L.cost u))
  have hopt : L.optimal s := (SparsePLSPoint.normalized_fixed_iff L.next
    (fun u=>unsignedValue (L.cost u)) s).mp hs
  obtain ⟨z,hz,hc⟩:=loc_packed_chart L s hopt
  exact literal_rank_exists_positive L.packed z
    (coordinateList_pos L.system (allocWire_pos n (k+l+l) w)) hz hc

end ATG.PaperIVBalanced1080
