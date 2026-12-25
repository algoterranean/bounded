import PaperIIPCMRecordTransition
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordWireInverse
open PaperI.Native PCMKernelClosure PCMRecordHeadStep PCMRecordTransition

theorem decodeList_inverse {α β:Type} (f:α→Option β) (e:β→α)
    (h:∀ a b,f a=some b→a=e b) (as:List α) (bs:List β)
    (hd:decodeList f as=some bs):as=bs.map e := by
  induction as generalizing bs with
  | nil=>simpa [decodeList] using congrArg (Option.map (List.map e)) hd
  | cons a as ih=>
    cases he:f a with
    | none=>simp [decodeList,he] at hd
    | some b=>
      cases ht:decodeList f as with
      | none=>simp [decodeList,he,ht] at hd
      | some bs'=>
        have hb:b::bs'=bs:=by simpa [decodeList,he,ht] using hd
        subst bs
        rw [List.map_cons,h a b he,ih _ ht]

theorem decodeList_values {α β:Type} (f:α→Option β) (P:β→Prop)
    (h:∀ a b,f a=some b→P b) (as:List α) (bs:List β)
    (hd:decodeList f as=some bs):∀ b∈bs,P b := by
  induction as generalizing bs with
  | nil=>simp [decodeList] at hd;subst bs;simp
  | cons a as ih=>
    cases he:f a with
    | none=>simp [decodeList,he] at hd
    | some b=>
      cases ht:decodeList f as with
      | none=>simp [decodeList,he,ht] at hd
      | some bs'=>
        have hb:b::bs'=bs:=by simpa [decodeList,he,ht] using hd
        subst bs
        intro c hc
        rcases List.mem_cons.mp hc with rfl|hc
        · exact h _ _ he
        · exact ih _ ht _ hc

theorem decodeTrit_inverse {w:Word} {a:Nat} (h:decodeTrit w=some a):
    a<3 ∧ w=beBits 2 a := by
  rcases decodeTrit_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide

theorem head_list_inverse (T:Nat) (as:List Word) (bs:List Nat)
    (h:decodeList (decodeHot (T+1)) as=some bs):
    as=bs.map (oneHot (T+1)) ∧ ∀ b∈bs,b<T+1 :=
  ⟨decodeList_inverse _ _ (fun _ _ h=>(decodeHot_exact.mp h).2) _ _ h,
   decodeList_values _ _ (fun _ _ h=>(decodeHot_exact.mp h).1) _ _ h⟩

theorem trit_list_inverse (as:List Word) (bs:List Nat) (h:decodeList decodeTrit as=some bs):
    as=bs.map (beBits 2) ∧ ∀ b∈bs,b<3 :=
  ⟨decodeList_inverse _ _ (fun _ _ h=>(decodeTrit_inverse h).2) _ _ h,
   decodeList_values _ _ (fun _ _ h=>(decodeTrit_inverse h).1) _ _ h⟩

theorem cells_list_inverse (as:List (List Word)) (bs:List (List Nat))
    (h:decodeList (decodeList decodeTrit) as=some bs):
    as=bs.map (fun xs=>xs.map (beBits 2)) ∧ ∀ xs∈bs,∀ a∈xs,a<3 :=
  ⟨decodeList_inverse _ _ (fun _ _ h=>(trit_list_inverse _ _ h).1) _ _ h,
   decodeList_values _ _ (fun _ _ h=>(trit_list_inverse _ _ h).2) _ _ h⟩

theorem decodeWire_inverse (k:Kind) (q n T:Nat) (w:WireRow) (c:Config)
    (h:decodeWire k q n T w=some c):
    w=encodeWire k q n T c ∧ LocalShape k q n T c ∧ c.output.length<T+1 ∧
      (k=.decision→c.output=[]) := by
  cases hs:decodeHot (q+2) w.state with
  | none=>simp [decodeWire,hs] at h
  | some s=>
    cases hi:decodeHot (n+2) w.inputHead with
    | none=>simp [decodeWire,hs,hi] at h
    | some ih=>
      cases hh:decodeList (decodeHot (T+1)) w.workHeads with
      | none=>simp [decodeWire,hs,hi,hh] at h
      | some wh=>
        cases hw:decodeList (decodeList decodeTrit) w.workCells with
        | none=>simp [decodeWire,hs,hi,hh,hw] at h
        | some wc=>
          have hS: s<q+2 ∧ w.state=oneHot (q+2) s:=decodeHot_exact.mp hs
          have hI: ih<n+2 ∧ w.inputHead=oneHot (n+2) ih:=decodeHot_exact.mp hi
          have hH:=head_list_inverse _ _ _ hh
          have hW:=cells_list_inverse _ _ hw
          by_cases hDim: wh.length=tapes k ∧ wc.length=tapes k ∧ ∀ xs∈wc,xs.length=T+1
          · have shape (out:Word):LocalShape k q n T ⟨s,ih,wh,wc,out⟩ := by
              refine ⟨?_,hI.1,hDim.1,hDim.2.1,?_,?_,?_⟩
              · change s≤q+1;have :=hS.1;omega
              · intro j hj
                rw [getD_eq_getElem' _ _ _ (by omega : j<wh.length)]
                exact hH.2 _ (List.getElem_mem _)
              · intro j hj
                rw [getD_eq_getElem' _ _ _ (by omega : j<wc.length)]
                exact hDim.2.2 _ (List.getElem_mem _)
              · intro j hj
                rw [getD_eq_getElem' _ _ _ (by omega : j<wc.length)]
                exact hW.2 _ (List.getElem_mem _)
            cases k
            · cases ho:decodeHot (T+1) w.outLength with
              | none=>simp [decodeWire,hs,hi,hh,hw,List.all_eq_true,hDim.1,hDim.2.1,hDim.2.2,ho] at h
              | some l=>
                have hO:=decodeHot_exact.mp ho
                by_cases hp:w.outBits.length=T+1 ∧ w.outBits=w.outBits.take l++List.replicate (T+1-l) false
                · have hb:(w.outBits==w.outBits.take l++List.replicate (T+1-l) false)=true:=beq_iff_eq.mpr hp.2
                  have hPB:(w.outBits.length==T+1 && w.outBits==w.outBits.take l++List.replicate (T+1-l) false)=true:=by
                    rw [Bool.and_eq_true];exact ⟨beq_iff_eq.mpr hp.1,hb⟩
                  have hc:⟨s,ih,wh,wc,w.outBits.take l⟩=c:=by
                    have ht:=h
                    simp [decodeWire,hs,hi,hh,hw,hDim.1,hDim.2.1,hDim.2.2,ho,hPB,hp.1,hb] at ht
                    first | exact ht | exact ht.2 | exact ht.2.2
                  subst c
                  have hl:(w.outBits.take l).length=l:=by simp [List.length_take,hp.1,Nat.min_eq_left (by omega : l≤T+1)]
                  refine ⟨?_,shape _,by simpa [hl] using hO.1,by simp⟩
                  cases w
                  simp only [encodeWire,if_pos rfl,WireRow.mk.injEq,hl]
                  exact ⟨hS.2,hI.2,hH.1,hW.1,hO.2,hp.2⟩
                · simp [decodeWire,hs,hi,hh,hw,List.all_eq_true,hDim.1,hDim.2.1,hDim.2.2,ho,hp] at h
            · by_cases hp:w.outLength=[] ∧ w.outBits=[]
              · have hc:⟨s,ih,wh,wc,[]⟩=c:=by
                  have ht:=h
                  simp [decodeWire,hs,hi,hh,hw,hDim.1,hDim.2.1,hDim.2.2,hp.1,hp.2] at ht
                  exact ht.2
                subst c
                refine ⟨?_,shape _,by simp,by simp⟩
                cases w
                simp [encodeWire] at hS hI hH hW hp ⊢
                exact ⟨hS.2,hI.2,hH.1,hW.1,hp.1,hp.2⟩
              · simp [decodeWire,hs,hi,hh,hw,List.all_eq_true,hDim.1,hDim.2.1,hDim.2.2,hp] at h
          · simp [decodeWire,hs,hi,hh,hw,List.all_eq_true,and_assoc,hDim] at h

end ATG.PaperII.PCMRecordWireInverse

#print axioms ATG.PaperII.PCMRecordWireInverse.decodeList_inverse
#print axioms ATG.PaperII.PCMRecordWireInverse.decodeList_values
#print axioms ATG.PaperII.PCMRecordWireInverse.decodeTrit_inverse
#print axioms ATG.PaperII.PCMRecordWireInverse.head_list_inverse
#print axioms ATG.PaperII.PCMRecordWireInverse.trit_list_inverse
#print axioms ATG.PaperII.PCMRecordWireInverse.cells_list_inverse
#print axioms ATG.PaperII.PCMRecordWireInverse.decodeWire_inverse
