import PaperIIPCMTraceFirstState
import PaperIIPCMDecodeStateLink
namespace ATG.PaperII.PCMTraceFirstDecoded
open PaperI.Native PCMKernelClosure PCMTraceDims PCMTraceFirstState PCMDecodeStateLink

theorem firstTerminal_decoded (k:Kind) (acceptOnly:Bool) (q:Nat) (F:Word) (T:Nat) (w:Word) (j:Nat)
    (R:List Word) (Z:List WireRow) (C:List Config) (default:Config)
    (h:unpackTrace k q F.length T w=some (R,Z))
    (hc:decodeList (decodeWire k q F.length T) Z=some C) :
    firstTerminal k acceptOnly (data q F T w j)=true ↔
      0<T ∧ (∀ i<T,(C.getD i default).state<q) ∧
        ((C.getD T default).state=q ∨ acceptOnly=false ∧ (C.getD T default).state=q+1) :=by
  obtain ⟨hg,_⟩:=unpackTrace_exact.mp h
  have hZlen:Z.length=T+1:=((listCodec_good _ _ _).mp hg.2).1
  have hstate:∀ i≤T,decodeHot (q+2)
      (Z.getD i (encodeWire k q F.length T (initial k none T))).state=some (C.getD i default).state:=by
    intro i hi
    have hz:decodeWire k q F.length T (Z.getD i (encodeWire k q F.length T (initial k none T)))=some (C.getD i default):=
      (decodeList_get _ _ _ hc).2 i (by omega) _ _
    exact decodeWire_state hz
  rw [firstTerminal_exact k acceptOnly q F T w j R Z h]
  constructor
  · rintro ⟨ht,hl,hend⟩
    refine ⟨ht,?_,?_⟩
    · intro i hi
      obtain ⟨s,hs,hlt⟩:=hl i hi
      have he:s=(C.getD i default).state:=Option.some.inj (hs.symm.trans (hstate i (by omega)))
      exact he ▸ hlt
    · obtain ⟨s,hs,hfinal⟩:=hend
      have he:s=(C.getD T default).state:=Option.some.inj (hs.symm.trans (hstate T (by omega)))
      exact he ▸ hfinal
  · rintro ⟨ht,hl,hend⟩
    exact ⟨ht,fun i hi=>⟨_,hstate i (by omega),hl i hi⟩,_,hstate T (by omega),hend⟩

#print axioms firstTerminal_decoded
end ATG.PaperII.PCMTraceFirstDecoded
