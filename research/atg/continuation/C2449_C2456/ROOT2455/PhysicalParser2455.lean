import NativePhysicalCNF2455
namespace ATG.PhysicalRun2455
open ATG.PaperII ATG.PaperII.TMLocal2445 ATG.PaperII.LocalTableau2445
open ATG.PaperII.InitSelector2453 ATG.PaperII.HistoricalCook2429 Selector
open ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut
open G2444 PNP.TM PNP.Strings PNP.Complexity
noncomputable section
set_option maxHeartbeats 1800000

/-- The explicit formed valuation is exactly the chart, certificate and
all local transition rows, not an existential fresh witness. -/
theorem valuation_eq_extend {n k : Nat} (tm : TM k) (width time : Polynomial)
    (x : Args n) (w : Nat) (hw:w.size≤width.eval (rawTuple x).length) :
    let s:=rawTuple x
    let d:=width.eval s.length
    let cert:=paddedBits d w
    valuationWord tm width time x w =
      List.ofFn (extendRun (T:=physicalTime time s d)
        (physicalProgram tm time s d) (selected d cert)) := by
  dsimp only
  let s:=rawTuple x
  let d:=width.eval s.length
  let cert:=paddedBits d w
  let T:=physicalTime time s d
  let B:=physicalB time s d
  let F:=fieldCount k B
  let P:=physicalProgram tm time s d
  let a:=extendRun (T:=T) P (selected d cert)
  have hc:cert.length=d:=paddedBits_length _ _ hw
  have hLen:(encodeSD s cert).length=inputLength s d:=inputLength_exact _ _ _ hc
  have hT:T=time.eval (encodeSD s cert).length:=by rw [hLen];rfl
  have hB:B=(encodeSD s cert).length+T+1:=by rw [hLen];rfl
  change valuationWord tm width time x w = List.ofFn a
  refine (valuation_bridge tm width time x w d (T:=T) B F (countVars d F T) rfl
    (encodeSD s cert) rfl hT hB rfl rfl (fun i=>a ⟨i % countVars d F T, Nat.mod_lt _ (by unfold countVars;omega)⟩) ?_ ?_ ?_).trans ?_
  · have h0:0<countVars d F T:=by unfold countVars;omega
    change a ⟨0%countVars d F T,_⟩=true
    have e:(⟨0%countVars d F T, Nat.mod_lt _ h0⟩:Fin (countVars d F T))=inputAddr (F:=F) (T:=T) (0:Fin (d+1)) := Fin.ext (by simp [inputAddr])
    rw [e]; dsimp [a]; rw [extend_input]
    rfl
  · intro j hj
    have hN:j+1<countVars d F T:=by unfold countVars;omega
    have e:(⟨(j+1)%countVars d F T,Nat.mod_lt _ (by unfold countVars;omega)⟩:Fin (countVars d F T))=
      inputAddr (F:=F) (T:=T) (⟨j+1,by omega⟩:Fin (d+1)):=Fin.ext (by simp [inputAddr,Nat.mod_eq_of_lt hN])
    change a _=_
    rw [e]; dsimp [a]; rw [extend_input]
    simp [selected]; rfl
  · intro t ht j hj
    let i:=rowAddr (d:=d) (T:=T) (⟨t,by omega⟩:Fin (T+1)) (⟨j,hj⟩:Fin F)
    have hi:i.val<countVars d F T:=i.isLt
    have e:(⟨(d+1+t*F+j)%countVars d F T,Nat.mod_lt _ (by unfold countVars;omega)⟩:Fin (countVars d F T))=i:=Fin.ext (by
      change i.val%countVars d F T=i.val
      exact Nat.mod_eq_of_lt hi)
    change a _=true↔_
    rw [e]; dsimp [a,i]; rw [extend_row]
    rw [physicalProgram_run tm time s cert d hc t ht]
    simp [realRow]; rfl
  · congr 1
    funext i
    congr 1
    apply Fin.ext
    exact Nat.mod_eq_of_lt i.isLt

/-- Raw CNF evaluation on the complete formed valuation succeeds exactly
when the ordinary machine accepts its padded original certificate. -/
theorem physical_lift {n k : Nat} (tm : TM k) (width time : Polynomial)
    (x : Args n) (w : Nat) (hw:w.size≤width.eval (rawTuple x).length)
    (ha:(steps tm (initConfig tm (encodeSD (rawTuple x)
        (paddedBits (width.eval (rawTuple x).length) w)))
        (time.eval (encodeSD (rawTuple x) (paddedBits (width.eval (rawTuple x).length) w)).length)).state=.halted .accept) :
    RawParser.verify (encodeCNF (physicalCNF tm time (rawTuple x) (width.eval (rawTuple x).length)))
      (valuationWord tm width time x w++[true])=true := by
  rw [valuation_eq_extend tm width time x w hw]
  apply tableau_parser_complete
  · rfl
  · exact (physicalProgram_accept tm time _ _ _ (paddedBits_length _ _ hw)).mpr ha

/-- Every accepted native assignment, not merely a correctly generated
valuation, projects to the original certificate and a real accepting run. -/
theorem physical_project {k : Nat} (tm : TM k) (time : Polynomial) (s : BitString) (d z : Nat)
    (h:RawParser.verify (encodeCNF (physicalCNF tm time s d)) z.bits=true) :
    let cert:=(z.bits.drop 1).take d
    (steps tm (initConfig tm (encodeSD s cert)) (time.eval (encodeSD s cert).length)).state=.halted .accept := by
  dsimp only
  let T:=physicalTime time s d
  let B:=physicalB time s d
  let F:=fieldCount k B
  let P:=physicalProgram tm time s d
  let N:=countVars d F T
  obtain ⟨a,ha,g,hg,hv⟩:=RawParser.verify_iff _ _ |>.mp h
  rw [←ha] at h
  change RawParser.verify (encodeCNF (tableauCNF P T)) (a++[true])=true at h
  have hlen:a.length=N:=(tableau_parser_sound P T a h).1
  let A:=readBits N a
  have he:List.ofFn A=a:=ofFn_readBits _ _ hlen
  have hs:satisfies (tableauCNF P T) A := by
    apply (tableau_parser P T A).mp
    rw [he]
    exact h
  obtain ⟨hchart,haccept⟩:=tableau_sound P T A hs
  let cert:=(a.drop 1).take d
  have hd:d+1≤a.length:=by rw [hlen];unfold N countVars;omega
  have hc:cert.length=d:=by simp [cert,List.length_take,Nat.min_eq_left (by omega : d≤a.length-1)]
  have hz:(z.bits.drop 1).take d=cert:=by
    rw [←ha]
    change ((a++[true]).drop 1).take d=(a.drop 1).take d
    rw [List.drop_append_of_le_length (by omega : 1≤a.length)]
    exact List.take_append_of_le_length (by simp;omega)
  have hi:(fun j=>A (inputAddr (F:=F) (T:=T) j))=selected d cert := by
    funext j
    by_cases h0:j.val=0
    · have e:j=0:=Fin.ext h0
      subst j
      exact hchart
    · have hj:j.val-1<d:=by have h':=j.isLt;omega
      have hb:j.val<a.length:=by have h':=j.isLt;omega
      have hbc:j.val-1<cert.length:=by rw [hc];exact hj
      unfold selected
      rw [if_neg h0,List.getElem?_eq_getElem hbc]
      change a.getD j.val false=cert[j.val-1]
      rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hb,Option.getD_some]
      simp only [cert,List.getElem_take,List.getElem_drop]
      congr 1
      omega
  rw [hi] at haccept
  rw [hz]
  exact (physicalProgram_accept tm time s cert d hc).mp haccept

#print axioms physical_project
#print axioms valuation_eq_extend
#print axioms physical_lift
end
end ATG.PhysicalRun2455
