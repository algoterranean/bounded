import TermWord2461
import PackedList2458
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII ATG.PaperII.BatchModel ATG.PaperII.PCMKernelClosure
open ATG.PaperII.PackedList2458 ATG.C2438 ATG.BinaryPVFormation ATG.BinaryPVCut
noncomputable section

theorem residual_native_legal:
 ∃ f:Word→Word,WRep f ∧ ∀ L:List Word,
  (∀ F∈L,(RawParser.parse F).isSome=true) →
    f (ConePack.encode L)=residual L := by
 obtain ⟨count,hcount⟩:=actual_packed_length_formed
 obtain ⟨lookup,hlookup⟩:=actual_packed_lookup_decoded_formed
 let t:=residualTerm count (.compose lookup)
 obtain ⟨f,hf,he⟩:=actual_formed_unary_WRep t
 refine ⟨f,hf,fun L hL=>?_⟩
 let fs:=L.map parsed
 have heq:fs.map encodeCNF=L := by
   unfold fs
   rw [List.map_map]
   calc
     _ = L.map id := List.map_congr_left (fun F hF=>by
       have hf:=hL F hF
       cases h:RawParser.parse F with
       | none=>simp [h] at hf
       | some g=>change encodeCNF (parsed F)=F
                 rw [parsed,h,Option.getD_some]
                 exact RawParser.parse_sound h)
     _ = _ := List.map_id _
 rw [←heq,he]
 apply residualTerm_exact count (.compose lookup) fs (fun _=>markNum (ConePack.encode (fs.map encodeCNF))) rfl
 · rw [hcount,ConePack.decode_complete];simp
 · intro i hi
   have hi':i<(fs.map encodeCNF).length:=by simpa using hi
   have ha:push i (fun _ :Fin 1=>markNum (ConePack.encode (fs.map encodeCNF))) =
       ![i,markNum (ConePack.encode (fs.map encodeCNF))] := by
     funext j
     cases j using Fin.cases with
     | zero=>rfl
     | succ j=>have hj:j=0:=Fin.eq_zero j;subst j;rfl
   change evalTerm lookup _=_
   rw [ha,hlookup (fs.map encodeCNF) i hi',List.getElem_map]
   change decodeBits (rawBody fs[i]++[true])=markNum (rawBody fs[i])
   rw [←decode_bits (markNum (rawBody fs[i])),marked_bits]
#print axioms residual_native_legal
end
end ATG.PaperII.RawGuard2461
