import PaperIISourceMarkerClosure
import Mathlib.Data.Countable.Basic
import Mathlib.Logic.Encodable.Basic
/-! The full native source class has a genuine countable enumeration,
not necessarily computable (totality proof may be undecidable).
Coverage, common positive/key source hull and zero constant are
therefore mathematical facts for this full class. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceEnumeration
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FairProducer ATG.PaperII.SourceModel
open ATG.PaperII ATG.PaperII.SaturatedSourceHull ATG.PaperII.SourceMarkerClosure
abbrev Bits := PaperI.Native.Bits

def emptyCode : Code := ⟨1,List.replicate 36 ⟨1,[0,0,1,1,1,0]⟩⟩

theorem empty_legal : Legal .search emptyCode := by
  refine ⟨by decide,by decide,?_⟩
  intro r hr
  have he:r=⟨1,[0,0,1,1,1,0]⟩:=by simpa [emptyCode,List.mem_replicate] using hr
  subst r
  decide

theorem empty_step (x : Bits) :
    step .search (some emptyCode) x (initial .search (some emptyCode) 1)=
      ⟨1,0,[0,0],[[0,0],[0,0]],[]⟩ := by
  have hr:actualRule .search emptyCode x (initial .search (some emptyCode) 1)=⟨1,[0,0,1,1,1,0]⟩:=rfl
  rw [step,if_pos (by decide),hr]
  simp [applyRow,initial,emptyCode,tapes,moveInput,moveHead,appendAction,List.range_succ,List.replicate_succ]

def emptyRoutine : Routine where
  code:=emptyCode
  legal:=empty_legal
  coeff:=1
  degree:=0
  stops:=by intro x; change 1≤(step .search (some emptyCode) x (initial .search (some emptyCode) 1)).state; rw [empty_step]

theorem empty_value (x : Bits) : value emptyRoutine x=[] := by
  have ht:firstTime emptyRoutine x=1:=by
    have hh: firstTerminal (step .search (some emptyCode) x) 1 (initial .search (some emptyCode) 1) 1=some 1:=by
      rw [firstTerminal,if_neg (by decide),firstTerminal,empty_step]
      decide
    unfold firstTime
    change (firstTerminal (step .search (some emptyCode) x) 1 (initial .search (some emptyCode) 1) 1).getD 0=1
    rw [hh]; rfl
  unfold value
  rw [ht]
  change (step .search (some emptyCode) x (initial .search (some emptyCode) 1)).output=[]
  rw [empty_step]

def descriptor (P : Routine) : Bits×Nat×Nat := (markedCode .search P.code,P.coeff,P.degree)

theorem descriptor_inj : Function.Injective descriptor := by
  intro P Q h
  have he:markedCode .search P.code=markedCode .search Q.code:=congrArg Prod.fst h
  have hc:P.code=Q.code:=by
    have hp:=serialize_exact .search P.code P.legal
    rw [he,serialize_exact .search Q.code Q.legal] at hp
    exact (Option.some.inj hp).symm
  have hb:P.coeff=Q.coeff:=congrArg (fun p=>p.2.1) h
  have hd:P.degree=Q.degree:=congrArg (fun p=>p.2.2) h
  cases P; cases Q; simp_all

instance : Nonempty Routine := ⟨emptyRoutine⟩
instance : Countable Routine := descriptor_inj.countable

noncomputable def allRoutines : Nat→Routine := Classical.choose (exists_surjective_nat Routine)
theorem all_surj : Function.Surjective allRoutines := Classical.choose_spec (exists_surjective_nat Routine)
theorem all_covers : Covers allRoutines := by
  intro P
  obtain ⟨j,hj⟩:=all_surj P
  exact ⟨j,fun x=>by rw [hj]⟩

theorem represented_empty (U : Large Bits) (g : Nat→Routine) (hg:Covers g) :
    Represented U g (fun _=>[]) := by
  apply rep_saturate U g (covers_rep U g hg emptyRoutine)
  exact U.mono (fun x _=>(empty_value x).symm) U.whole

#print axioms empty_legal
#print axioms empty_step
#print axioms empty_value
#print axioms descriptor_inj
#print axioms all_surj
#print axioms all_covers
#print axioms represented_empty
end ATG.PaperII.SourceEnumeration
