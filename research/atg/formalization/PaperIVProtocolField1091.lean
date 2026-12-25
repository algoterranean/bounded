import PaperIVFullOracleProtocol1091
namespace ATG.PaperIVProtocolField1091
open ATG.PaperIVFullOracleProtocol1091 ATG.PaperIVSourceRequests1091
open ATG.PaperIVRequestSchedule1091 ATG.PaperIVRequestEncode1091 ATG.PaperIVPrimeConstruct1081
open ATG.PaperIVFieldCoordinate1080 ATG.PaperIVCoordinate1087 ATG.PaperIVPrimeSupply1079
open Polynomial

theorem emitted_request_valid (xs : List Bool) (r : EncodedRequest)
    (hr : r∈(sourceRequests xs).requests.filterMap decodeRequest) :
    ∃ q,decode r.query=some q ∧ valid 2 q=true ∧ r.query=reduction xs := by
  have hm : (r.p,r.query)∈((sourceRequests xs).requests.filterMap decodeRequest).map
      (fun r => (r.p,r.query)) := List.mem_map.2 ⟨r,hr,rfl⟩
  rw [(sourceRequests_exact xs).2.1] at hm
  have hq := (requestList_prime_bound xs r.p r.query hm).2.2.2
  cases hd : sourceDecode xs with
  | none => simp [requestList,hd] at hm
  | some i =>
    rcases i with ⟨n,m,F⟩
    have he : r.query=cnfBits F := by rw [hq,reduction,hd]
    refine ⟨cnfQuery F,?_,cnfQuery_valid F 2 (by decide),hq⟩
    rw [he]
    exact cnfBits_decode F

/-- Every actually emitted field request has precisely the recorded
field parameters; the ordinary oracle value is its genuine coordinate.
Thus the external oracle used by fullProtocol_correct is the intended
field-coordinate oracle, not a surrogate counting oracle. -/
theorem emitted_request_genuine (xs : List Bool) (r : EncodedRequest)
    (hr : r∈(sourceRequests xs).requests.filterMap decodeRequest) :
    ∃ q, decode r.query=some q ∧ valid 2 q=true ∧
      ∃ b : ZMod r.p, ∃ x : Pair r.p,
        b=(r.b:ZMod r.p) ∧ x=((r.a:ZMod r.p),(r.c:ZMod r.p)) ∧
        ∃ hp : r.p.Prime, ∃ hb : Irreducible (X^2-C b : (ZMod r.p)[X]),
          letI : Fact r.p.Prime := ⟨hp⟩
          letI : Fact (Irreducible (X^2-C b : (ZMod r.p)[X])) := ⟨hb⟩
          Irreducible (powerBinomial (pairEval b x) q.depth) ∧
          (baseCoordinate b (actualFieldCoordinate 2 q (pairEval b x) (by decide))).val=sourceCount xs%r.p := by
  obtain ⟨q,hdecode,hvalid,hsource⟩ := emitted_request_valid xs r hr
  have h := (sourceRequests_exact xs).2.2.1 r hr
  obtain ⟨hp,hp2,_,_,_,hparams⟩ := h
  obtain ⟨b,x,hb,hchoose,hirr,hcoord⟩ := odd_actual_query r.p hp hp2 r.query q hdecode hvalid
  have hsame : (b,x)=((r.b:ZMod r.p),((r.a:ZMod r.p),(r.c:ZMod r.p))) := Option.some.inj (hchoose.symm.trans hparams)
  refine ⟨q,hdecode,hvalid,b,x,congrArg Prod.fst hsame,congrArg Prod.snd hsame,hp,hb,hirr,?_⟩
  rw [hcoord,hsource,reduction_count_all xs 2 (by decide)]

#print axioms emitted_request_valid
#print axioms emitted_request_genuine
end ATG.PaperIVProtocolField1091
