import RuntimeResources
namespace ATG.PaperII.BatchRuntime2443
open BatchModel (Raw Row Pack Recipe Rep Unbounded GlobalSafety SearchClosure PackClosure HullSAT mask_correct)
open PCMEnum (Routine)
open ATG.PaperII (Large)

def defaultRow:Row:=⟨[],false,[]⟩

def selectedRow (r:Routine)(F:Nat→Raw)(k l:Nat)(m:Nat):Row:=
  (stage r m (F m) (k,l)).getD defaultRow

/-- Actual finite stage output extraction compiler obligations,
not a semantic premise: each field/lift is a fixed feasible recipe
on the represented arguments, using the whole pack. -/
def StageFields (r:Routine)(U:Large Nat)(recipes:Nat→Recipe Raw):Prop:=
  ∀ F k l,Rep U recipes F →
    PackClosure U recipes (concretePack l) (selectedRow r F k l)

/-- If fixed-stage fields are represented, every U-large actual chosen
stage has the correct hull SAT verdict. No ambient unsatisfiability
of an unmarked row is used. -/
theorem runtime_verdict (r:Routine)(U:Large Nat)(uu:Unbounded U)
    (recipes:Nat→Recipe Raw)(h:Nat→Nat→Raw)
    (safe:GlobalSafety (nativeChecker r) h)
    (closed:SearchClosure (nativeChecker r) recipes h)
    (fields:StageFields r U recipes)
    (F:Nat→Raw)(hF:Rep U recipes F)(k l:Nat)
    (hs:U.mem (fun m=>∃ row,fairRuntime r m (F m)=some ((k,l),row) ∧
      stage r m (F m) (k,l)=some row)):
    (HullSAT U recipes F ↔ U.mem (fun m=>(selectedRow r F k l m).bit=true)) ∧
    U.mem (fun m=>∃ row,fairRuntime r m (F m)=some ((k,l),row) ∧
      row=selectedRow r F k l m) := by
  have hp : U.mem (fun m=>BatchModel.ValidPack (nativeChecker r) m (generator k m) (concretePack l m)) := by
    apply U.mono _ hs
    intro m hm
    obtain ⟨row,hr,ht⟩:=hm
    obtain ⟨p,hp,hv,_,_⟩:=stage_sound r m (F m) (k,l) row ht
    simpa [concretePack,hp] using hv
  have hr : U.mem (fun m=>selectedRow r F k l m∈(concretePack l m).rows) := by
    apply U.mono _ hs
    intro m hm
    obtain ⟨row,hr,ht⟩:=hm
    obtain ⟨p,hp,hv,hm,he⟩:=stage_sound r m (F m) (k,l) row ht
    simpa [concretePack,hp,selectedRow,ht] using hm
  have he : U.mem (fun m=>(selectedRow r F k l m).raw=F m) := by
    apply U.mono _ hs
    intro m hm
    obtain ⟨row,hr,ht⟩:=hm
    obtain ⟨p,hp,hv,hm,he⟩:=stage_sound r m (F m) (k,l) row ht
    simpa [selectedRow,ht] using he
  have hsat : HullSAT U recipes F ↔ HullSAT U recipes (fun m=>(selectedRow r F k l m).raw) := by
    constructor <;> rintro ⟨W,rW,hW⟩ <;> refine ⟨W,rW,?_⟩
    · exact U.mono (fun m hm=>by simpa only [hm.1] using hm.2) (U.inter he hW)
    · exact U.mono (fun m hm=>by simpa only [←hm.1] using hm.2) (U.inter he hW)
  refine ⟨hsat.trans (mask_correct _ _ _ safe closed U uu
    (generator k) (concretePack l) (selectedRow r F k l) (fields F k l hF) hp hr),?_⟩
  apply U.mono _ hs
  intro m hm
  obtain ⟨row,hr,ht⟩:=hm
  exact ⟨row,hr,by simp [selectedRow,ht]⟩

#print axioms runtime_verdict
end ATG.PaperII.BatchRuntime2443
