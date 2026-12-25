import PaperIIControllerCleanupCore
import PaperIINormalizedSearch

/-! Actual variable-width setup and cleanup physical row serialization
for the normalized native search controller. The literal base/phase
and four scanned trits are supplied as unary fields. A finite nested
native condition selects exactly the original cleanup branch; its
destination is encoded at the actual new state width and every action
is the actual two-bit trit. -/
namespace ATG.PaperII.ControllerCleanupRows
open PaperI.Native Loader PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordHeadStep
open ControllerWordOps PCMWordCompFull
open CanonicalClockNative (U)
open ConePack
set_option maxHeartbeats 200000

theorem action_list_all (P:WF→Prop)
    (h0:P (num 0))(h1:P (num 1))(h2:P (num 2))
    (hO:P (nth 2))(hA:P (nth 3))(hC:P (nth 4))(hT:P (nth 5))
    (fs:List WF)(h:fs=A0∨fs=A1∨fs=A2∨fs=A3∨fs=A4∨fs=A5∨fs=AS):
    ∀ f∈fs,P f:=by
  rcases h with h|h|h|h|h|h|h <;> rw [h] <;>
    simp only [A0,A1,A2,A3,A4,A5,AS,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      h0,h1,h2,hO,hA,hC,hT,and_self,and_true]

theorem actions_rep (fs:List WF)(h:fs=A0∨fs=A1∨fs=A2∨fs=A3∨fs=A4∨fs=A5∨fs=AS):
    ∀ f∈fs,WRep f:=
  action_list_all WRep (num_rep 0) (num_rep 1) (num_rep 2)
    (nth_rep 2) (nth_rep 3) (nth_rep 4) (nth_rep 5) fs h

def clean : WF :=
  sel (eqOffset 0) (emit (offset 1) A0)
    (sel (eqOffset 1) (sel (eqTimer 1) (emit (offset 1) A1) (emit (offset 2) A2))
      (sel (eqOffset 2) (sel (eqTimer 0) (emit (offset 3) A3) (emit (offset 2) A4))
        (sel (eqOffset 3) (emit (offset 4) A5)
          (sel (eqTimer 2) (emit (offset 5) A3) (emit (offset 4) A5)))))

theorem clean_rep:WRep clean:=by
  unfold clean
  refine sel_rep _ _ _ (eqOffset_rep 0) (emit_rep _ _ (offset_rep 1) (actions_rep A0 (Or.inl rfl))) ?_
  refine sel_rep _ _ _ (eqOffset_rep 1) ?_ ?_
  · exact sel_rep _ _ _ (eqTimer_rep 1) (emit_rep _ _ (offset_rep 1) (actions_rep A1 (Or.inr (Or.inl rfl))))
      (emit_rep _ _ (offset_rep 2) (actions_rep A2 (Or.inr (Or.inr (Or.inl rfl)))))
  · refine sel_rep _ _ _ (eqOffset_rep 2) ?_ ?_
    · exact sel_rep _ _ _ (eqTimer_rep 0) (emit_rep _ _ (offset_rep 3) (actions_rep A3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        (emit_rep _ _ (offset_rep 2) (actions_rep A4 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
    · refine sel_rep _ _ _ (eqOffset_rep 3) (emit_rep _ _ (offset_rep 4) (actions_rep A5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) ?_
      exact sel_rep _ _ _ (eqTimer_rep 2) (emit_rep _ _ (offset_rep 5) (actions_rep A3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        (emit_rep _ _ (offset_rep 4) (actions_rep A5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))

def setup :WF:=emit (num 1) AS
theorem setup_rep:WRep setup:=emit_rep _ _ (num_rep 1) (actions_rep AS (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

theorem action_bound (b p o a c t:Nat)(ho:o<3)(ha:a<3)(hc:c<3)(ht:t<3)
    (fs:List WF)(h:fs=A0∨fs=A1∨fs=A2∨fs=A3∨fs=A4∨fs=A5∨fs=AS):
    ∀ f∈fs,(f (input b p o a c t)).length<3 :=by
  apply action_list_all (fun f=>(f (input b p o a c t)).length<3) _ _ _ _ _ _ _ fs h
  · change (U 0).length<3;decide
  · change (U 1).length<3;decide
  · change (U 2).length<3;decide
  · rw [input_nth2];simpa only [U,List.length_replicate] using ho
  · rw [input_nth3];simpa only [U,List.length_replicate] using ha
  · rw [input_nth4];simpa only [U,List.length_replicate] using hc
  · rw [input_nth5];simpa only [U,List.length_replicate] using ht

theorem emit_offset (b p o a c t j:Nat)(fs:List WF)(hj:j≤6)
    (ho:o<3)(ha:a<3)(hc:c<3)(ht:t<3)
    (h:fs=A0∨fs=A1∨fs=A2∨fs=A3∨fs=A4∨fs=A5∨fs=AS):
    emit (offset j) fs (input b p o a c t)=
      rowBits .decision (b+5) ⟨b+j,fs.map (fun f=>(f (input b p o a c t)).length)⟩ :=
  emit_exact _ _ _ _ _ _ _ _ _ (offset_exact ..) (by omega) (action_bound _ _ _ _ _ _ ho ha hc ht _ h)

theorem setup_exact (b p o a c t:Nat)(C:Code)(x:Bits):
    setup (input b p o a c t)=rowBits .decision (b+5) (NormalizedSearch.setup C x) :=by
  unfold setup
  rw [emit_exact b p o a c t 1 (num 1) AS (by rfl) (by omega)]
  · simp only [AS,List.map_cons,List.map_nil,num,U,List.length_replicate,NormalizedSearch.setup]
  · intro f hf
    simp only [AS,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> simp [num,U]

theorem clean_exact (C:Code)(x:Bits)(p o a c t:Nat)
    (ho:o<3)(ha:a<3)(hc:c<3)(ht:t<3):
    clean (input (NormalizedSearch.base C x) p o a c t)=
      rowBits .decision (NormalizedSearch.q C x) (NormalizedSearch.cleanRow C x p o a c t) :=by
  unfold clean sel
  simp only [eqOffset_exact,eqTimer_exact,decide_eq_true_eq,NormalizedSearch.cleanRow,NormalizedSearch.q]
  let b:=NormalizedSearch.base C x
  have h0:emit (offset 1) A0 (input b p o a c t)=rowBits .decision (b+5) ⟨b+1,[0,o,a,c,t,1,1,1,1,1,0]⟩:=by
    rw [emit_offset _ _ _ _ _ _ _ _ (by omega) ho ha hc ht (Or.inl rfl)]
    simp only [A0,List.map_cons,List.map_nil,num,U,List.length_replicate,input_nth2,input_nth3,input_nth4,input_nth5]
  have h1:emit (offset 1) A1 (input b p o a c t)=rowBits .decision (b+5) ⟨b+1,[0,o,a,c,1,1,1,0,0,0,0]⟩:=by
    rw [emit_offset _ _ _ _ _ _ _ _ (by omega) ho ha hc ht (Or.inr (Or.inl rfl))]
    simp only [A1,List.map_cons,List.map_nil,num,U,List.length_replicate,input_nth2,input_nth3,input_nth4]
  have h2:emit (offset 2) A2 (input b p o a c t)=rowBits .decision (b+5) ⟨b+2,[0,o,a,c,t,1,1,1,1,1,1]⟩:=by
    rw [emit_offset _ _ _ _ _ _ _ _ (by omega) ho ha hc ht (Or.inr (Or.inr (Or.inl rfl)))]
    simp only [A2,List.map_cons,List.map_nil,num,U,List.length_replicate,input_nth2,input_nth3,input_nth4,input_nth5]
  have h3:emit (offset 3) A3 (input b p o a c t)=rowBits .decision (b+5) ⟨b+3,[0,o,0,0,0,1,1,1,1,1,1]⟩:=by
    rw [emit_offset _ _ _ _ _ _ _ _ (by omega) ho ha hc ht (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
    simp only [A3,List.map_cons,List.map_nil,num,U,List.length_replicate,input_nth2]
  have h4:emit (offset 2) A4 (input b p o a c t)=rowBits .decision (b+5) ⟨b+2,[0,o,0,0,t,1,1,1,2,2,2]⟩:=by
    rw [emit_offset _ _ _ _ _ _ _ _ (by omega) ho ha hc ht (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))]
    simp only [A4,List.map_cons,List.map_nil,num,U,List.length_replicate,input_nth2,input_nth5]
  have h5:emit (offset 4) A5 (input b p o a c t)=rowBits .decision (b+5) ⟨b+4,[0,o,0,0,0,1,1,1,0,0,0]⟩:=by
    rw [emit_offset _ _ _ _ _ _ _ _ (by omega) ho ha hc ht (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))]
    simp only [A5,List.map_cons,List.map_nil,num,U,List.length_replicate,input_nth2]
  have h6:emit (offset 5) A3 (input b p o a c t)=rowBits .decision (b+5) ⟨b+5,[0,o,0,0,0,1,1,1,1,1,1]⟩:=by
    rw [emit_offset _ _ _ _ _ _ _ _ (by omega) ho ha hc ht (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
    simp only [A3,List.map_cons,List.map_nil,num,U,List.length_replicate,input_nth2]
  dsimp [b] at h0 h1 h2 h3 h4 h5 h6
  rw [h0,h1,h2,h3,h4,h5,h6]
  by_cases e0:p=NormalizedSearch.base C x
  · simp [e0]
  · by_cases e1:p=NormalizedSearch.base C x+1
    · by_cases ht1:t=1 <;> simp [e0,e1,ht1]
    · by_cases e2:p=NormalizedSearch.base C x+2
      · by_cases ht0:t=0 <;> simp [e0,e1,e2,ht0]
      · by_cases e3:p=NormalizedSearch.base C x+3
        · simp [e0,e1,e2,e3]
        · by_cases ht2:t=2 <;> simp [e0,e1,e2,e3,ht2]

#print axioms action_list_all
#print axioms actions_rep
#print axioms clean_rep
#print axioms setup_rep
#print axioms action_bound
#print axioms emit_offset
#print axioms setup_exact
#print axioms clean_exact
end ATG.PaperII.ControllerCleanupRows
