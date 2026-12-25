import PaperIISourceNativeClosure
import PaperIIProducerAssembly

/-! A fixed standard number of represented coordinates can be packed
into the actual nested length-delimited native list format. No uniform
collection across a model-internal nonstandard number is claimed. -/
namespace ATG.PaperII.SourceFiniteEnv
open PaperI.Native PCMKernelClosure
open SourceModel SourceMarkerClosure SaturatedSourceHull SourceNativeClosure
abbrev Bits := PaperI.Native.Bits

theorem const_rep (U : Large Bits) (g : Nat→SourceModel.Routine) (hg:Covers g)
    (w : Word) : Represented U g (fun _=>w) := by
  obtain ⟨R,hR⟩:=wrep_has_routine _ (ProducerBasic.const_rep w)
  obtain ⟨j,hj⟩:=hg R
  exact ⟨j,U.mono (fun x _=>((hj x).trans (hR x)).symm) U.whole⟩

theorem cons_rep (U : Large Bits) (g : Nat→SourceModel.Routine) (hg:Covers g)
    (a b : Word→Word) (ha:Represented U g a) (hb:Represented U g b) :
    Represented U g (fun x=>RawParser.pairEncode (a x) (b x)) := by
  have h:=wrep_closed U g hg mark PCMMarker.marker_rep
    (fun x=>pairRaw (a x) (b x)) (pair_closed U g hg a b ha hb)
  apply rep_saturate U g h
  exact U.mono (fun x _=>(mark_pairRaw (a x) (b x)).symm) U.whole

theorem finite_rep (U : Large Bits) (g : Nat→SourceModel.Routine) (hg:Covers g)
    (fs : List (Word→Word)) (h:∀ f∈fs,Represented U g f) :
    Represented U g (fun x=>ConePack.encode (fs.map (fun f=>f x))) := by
  induction fs with
  | nil => exact const_rep U g hg [true]
  | cons f fs ih =>
    exact cons_rep U g hg f _ (h f (by simp)) (ih (fun a ha=>h a (by simp [ha])))

theorem finite_ofFn (U : Large Bits) (g : Nat→SourceModel.Routine) (hg:Covers g)
    {k : Nat} (f : Fin k→Word→Word) (h:∀ j,Represented U g (f j)) :
    Represented U g (fun x=>ConePack.encode (List.ofFn (fun j=>f j x))) := by
  induction k with
  | zero =>
    simpa only [List.ofFn_zero,ConePack.encode] using const_rep U g hg [true]
  | succ k ih =>
    simpa only [List.ofFn_succ,ConePack.encode] using
      cons_rep U g hg (f 0) (fun x=>ConePack.encode (List.ofFn (fun j:Fin k=>f j.succ x)))
        (h 0) (ih (fun j=>f j.succ) (fun j=>h j.succ))

#print axioms const_rep
#print axioms cons_rep
#print axioms finite_rep
#print axioms finite_ofFn
end ATG.PaperII.SourceFiniteEnv
