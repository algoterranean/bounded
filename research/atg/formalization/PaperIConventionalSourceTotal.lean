import PaperIConventionalSourceBadRun
import PaperIIPCMTotalSerial

namespace PaperI.ConventionalSourceMachine
open PNP.Strings PNP.Problems PNP.Intuitionistic.SATArithmetic PNP.Complexity
open ATG.PaperII PaperI.Native ATG.PaperII.PCMSearchTwin
open PaperI.ConventionalSourceGuard PaperI.ConventionalDecode
open ATG.PaperII.PCMCutoff (iter iter_shift iter_add)
open PCMKernelClosure PCMNormalizeSearch
set_option maxHeartbeats 1200000

theorem source_budget (n:Nat) : 12*n+3≤(n+2)^4 := by
  have hm:4*(n+1)≤(n+2)^2:=by nlinarith
  have hh:=Nat.mul_le_mul hm hm
  have hpow:(n+2)^2*(n+2)^2=(n+2)^4:=by ring
  rw [hpow] at hh
  nlinarith

def sourceStream (F:Word) : Word :=
  (baseRun sourceSpec F ((F.length+2)^4) ((F.length+2)^4)).output

theorem source_actual_run (F:Word) (T:Nat) (hT:F.length≤T) :
    ∃ t,t≤12*F.length+3 ∧
      (iter (step .search (some (code sourceSpec)) F)
        (initial .search (some (code sourceSpec)) T) t).state=q ∧
      ((∀ g,Decoded 0 [] [] F g →
        (iter (step .search (some (code sourceSpec)) F)
        (initial .search (some (code sourceSpec)) T) t).output=orderedCore g) ∧
       (decode F=none→
        (iter (step .search (some (code sourceSpec)) F)
        (initial .search (some (code sourceSpec)) T) t).output.length%3=1)) := by
  cases hd:decode F with
  | none=>
    have hbad:¬∃ g,Decoded 0 [] [] F g:=by
      rintro ⟨g,hg⟩
      have h:= (decode_exact _ _).mpr hg
      rw [hd] at h;contradiction
    obtain ⟨t,ht,hr⟩:=bad_run F [] T 0 [] [] [] (by simp) (by simpa using hT) (by decide) hbad
    refine ⟨t+1,by omega,?_⟩
    rw [show t+1=1+t by omega,iter_add _ _ 1 t]
    simp only [iter]
    rw [native_start]
    simp only [List.nil_append,tagState,List.isEmpty_nil,Bool.not_true,if_false,List.length_nil,Nat.zero_add,badFinal] at hr
    exact ⟨hr.1,fun g hg=>(hbad ⟨g,hg⟩).elim,fun _=>hr.2⟩
  | some g=>
    have hg:Decoded 0 [] [] F g:=(decode_exact _ _).mp hd
    obtain ⟨t,z,ht,hr⟩:=valid_run hg [] T (by simp) (by simpa using hT)
    refine ⟨t+1,by omega,?_⟩
    rw [show t+1=1+t by omega,iter_add _ _ 1 t]
    simp only [iter]
    rw [native_start]
    simp only [List.nil_append,tagState,List.isEmpty_nil,Bool.not_true,if_false,List.length_nil,Nat.zero_add,
      forwardPrefix,orderedCore,orderedFormula,convertFormula,List.reverse_nil,List.map_nil,List.flatten_nil,List.append_nil,if_true,Bool.false_eq_true,if_false] at hr
    rw [hr]
    refine ⟨rfl,?_,?_⟩
    · intro f hf
      have he:some g=some f:=hd.symm.trans ((decode_exact _ _).mpr hf)
      simp only [Option.some.injEq] at he
      subst f;rfl
    · intro h;contradiction

theorem source_stream_properties (F:Word) :
    (baseRun sourceSpec F ((F.length+2)^4) ((F.length+2)^4)).state=q ∧
    (∀ g,Decoded 0 [] [] F g→sourceStream F=orderedCore g) ∧
    (decode F=none→(sourceStream F).length%3=1) := by
  let T:=(F.length+2)^4
  have hb:=source_budget F.length
  obtain ⟨t,ht,hs,hg,hbad⟩:=source_actual_run F T (by dsimp [T];omega)
  have hT:t≤T:=by dsimp [T];omega
  have he:baseRun sourceSpec F T t=
      iter (step .search (some (code sourceSpec)) F) (initial .search (some (code sourceSpec)) T) t:=by
    rw [PCMTotalSerial.base_eq,PCMTotalSerial.iter_eq]
  have hstate:(baseRun sourceSpec F T t).state=q:=by rwa [he]
  have hfr:=PCMTotalSerial.base_frozen sourceSpec F T t (T-t) (by rw [hstate];rfl)
  rw [show t+(T-t)=T by omega,he] at hfr
  change (baseRun sourceSpec F T T).state=q ∧ _ ∧ _
  unfold sourceStream
  change _ ∧ (∀ g,Decoded 0 [] [] F g→(baseRun sourceSpec F T T).output=orderedCore g) ∧ _
  rw [hfr]
  exact ⟨hs,hg,hbad⟩

theorem source_stream_total : TotalRaw sourceStream := by
  refine ⟨sourceSpec,4,by decide,?_⟩
  intro F T hT
  let B:=(F.length+2)^4
  have hb:B≤T:=hT
  refine ⟨B,le_rfl,?_⟩
  have hprop:=source_stream_properties F
  have hp:=FairProducer.pad_iterate .search (code sourceSpec) F B (T-B) B
    (Loader.serialize_exact _ _ (code_legal sourceSpec)) le_rfl
  rw [show B+(T-B)=T by omega,←PCMTotalSerial.base_eq,←PCMTotalSerial.base_eq] at hp
  rw [hp]
  exact ⟨hprop.1,rfl⟩

#print axioms source_budget
#print axioms source_actual_run
#print axioms source_stream_properties
#print axioms source_stream_total
end PaperI.ConventionalSourceMachine
