import PaperIVSourceRequests1091
import PaperIVCRTOracleBit1089
namespace ATG.PaperIVReplyCollect1091
open ATG.PaperIVRequestEncode1091 ATG.PaperIVRequestSchedule1091 ATG.PaperIVSourceRequests1091
open ATG.PaperIVCoordinate1087 ATG.PaperIVCRTSearch1089 ATG.PaperIVPrimeSupply1079

structure ReplyRun where
  pairs : List (List Unit × List Unit)
  ticks : Nat

/-- Read each actual emitted request's header and copy the actual
oracle answer unary word. The queried field computation is external
and is not counted as part of CRT postprocessing. -/
def collect (O : List Bool→List Unit) : List (List Bool) → ReplyRun
  | [] => ⟨[],1⟩
  | s::ss =>
    let t := collect O ss
    match decodeRequest s with
    | none => ⟨t.pairs,t.ticks+4*(s.length+1)⟩
    | some r => ⟨(List.replicate r.p (),O s)::t.pairs,
        t.ticks+4*(s.length+r.p+(O s).length+1)⟩

def answerOK (O : List Bool→List Unit) (s : List Bool) : Prop :=
  ∀ r,decodeRequest s=some r → (O s).length=acceptedCount 2 r.query%r.p

theorem collect_exact (O : List Bool→List Unit) (ss : List (List Bool))
    (hO : ∀ s∈ss,answerOK O s) :
    (collect O ss).pairs=(ss.filterMap decodeRequest).map
      (fun r => (List.replicate r.p (),List.replicate (acceptedCount 2 r.query%r.p) ())) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have ht := ih (fun t ht => hO t (by simp [ht]))
    cases h : decodeRequest s with
    | none => simp [collect,h,ht]
    | some r =>
      have he : O s=List.replicate (acceptedCount 2 r.query%r.p) () := by
        apply unitList_length_inj
        rw [List.length_replicate]
        exact hO s (by simp) r h
      simp [collect,h,ht,he]

theorem collect_cost (O : List Bool→List Unit) (ss : List (List Bool)) (B Q : Nat)
    (hsize : ∀ s∈ss,s.length≤Q)
    (hvalid : ∀ r∈ss.filterMap decodeRequest,paramsValid r ∧ r.p≤B)
    (hO : ∀ s∈ss,answerOK O s) :
    (collect O ss).ticks≤ss.length*4*(Q+B+B+1)+1 := by
  induction ss with
  | nil => simp [collect]
  | cons s ss ih =>
    have ht := ih (fun t ht=>hsize t (by simp [ht])) (fun r hr=>hvalid r (by
      cases hh:decodeRequest s <;> simp [hh,hr])) (fun t ht=>hO t (by simp [ht]))
    have hs := hsize s (by simp)
    cases h : decodeRequest s with
    | none =>
      simp only [collect,h,List.length_cons]
      rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
      omega
    | some r =>
      have hv := hvalid r (by simp [h])
      have hp := hv.1.1.pos
      have hlen := hO s (by simp) r h
      have hrb : (O s).length≤B := by rw [hlen]; exact (Nat.mod_lt _ hp).le.trans hv.2
      simp only [collect,h,List.length_cons]
      rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
      have hb := hv.2
      omega

#print axioms collect_exact
#print axioms collect_cost
end ATG.PaperIVReplyCollect1091
