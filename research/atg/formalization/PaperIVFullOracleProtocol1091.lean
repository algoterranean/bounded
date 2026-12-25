import PaperIVReplyCollect1091
namespace ATG.PaperIVFullOracleProtocol1091
open ATG.PaperIVReplyCollect1091 ATG.PaperIVSourceRequests1091 ATG.PaperIVRequestEncode1091
open ATG.PaperIVRequestSchedule1091 ATG.PaperIVCoordinate1087 ATG.PaperIVCoordinate1077
open ATG.PaperIVPrimeSupply1079 ATG.PaperIVCRTWidths1088 ATG.PaperIVCRTBitFold1089 ATG.PaperIVCRTOracleBit1089
open ATG.PaperIVCoordinate1088 ATG.BinaryPVCut

/-- The full explicit oracle protocol: construct actual encoded
geometric requests, collect their unary-small replies, and perform
CRT on actual fixed-width binary registers. Oracle evaluation itself
is external, as in a polynomial-time Turing reduction. -/
def fullProtocol (xs : List Bool) (O : List Bool→List Unit) : CRTState :=
  let s := sourceRequests xs
  let r := collect O s.requests
  let k := crtWidth (primeBound xs.length)
  let z := reconstruct k r.pairs
  ⟨z.modulus,z.answer,s.ticks+r.ticks+z.ticks⟩

def fullBudget (L : Nat) : Nat :=
  let B := primeBound L
  let Q := 4*(B+1)+8*L^2+16*L+6
  let k := crtWidth B
  protocolBudget L+(B+1)*4*(Q+B+B+1)+1+(B+1)*stageBudget B k+2*k+2

theorem collected_source (xs : List Bool) (O : List Bool→List Unit)
    (hO : ∀ s∈(sourceRequests xs).requests,answerOK O s) :
    (collect O (sourceRequests xs).requests).pairs=
    (requestList xs).map (fun z => (List.replicate z.1 (),List.replicate (acceptedCount 2 z.2%z.1) ())) := by
  rw [collect_exact O _ hO]
  have h := (sourceRequests_exact xs).2.1
  have he := congrArg (fun l : List (Nat×List Bool) =>
      l.map (fun z => (List.replicate z.1 (),List.replicate (acceptedCount 2 z.2%z.1) ()))) h
  dsimp only at he
  rw [List.map_map] at he
  exact he

theorem answer_collect_bound (xs : List Bool) (O : List Bool→List Unit)
    (hO : ∀ s∈(sourceRequests xs).requests,answerOK O s) :
    let B := primeBound xs.length
    let Q := 4*(B+1)+8*xs.length^2+16*xs.length+6
    (collect O (sourceRequests xs).requests).ticks≤(B+1)*4*(Q+B+B+1)+1 := by
  let B := primeBound xs.length
  let Q := 4*(B+1)+8*xs.length^2+16*xs.length+6
  obtain ⟨hlen,hmap,hv,hs,_⟩ := sourceRequests_exact xs
  have hvalid : ∀ r∈(sourceRequests xs).requests.filterMap decodeRequest,paramsValid r ∧ r.p≤B := by
    intro r hr
    have hm : (r.p,r.query)∈((sourceRequests xs).requests.filterMap decodeRequest).map
      (fun r => (r.p,r.query)) := List.mem_map.2 ⟨r,hr,rfl⟩
    rw [hmap] at hm
    exact ⟨hv r hr,(requestList_prime_bound xs r.p r.query hm).2.2.1⟩
  have hc := collect_cost O (sourceRequests xs).requests B Q hs hvalid hO
  have hlen' : (sourceRequests xs).requests.length≤B+1 := hlen.le.trans (requestList_count xs)
  exact hc.trans (by
    have hh := Nat.mul_le_mul_right 4 hlen'
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hh) _)

theorem source_count_bound {n m : Nat} (F : CNF3 n m) (xs : List Bool)
    (h : sourceDecode xs=some ⟨n,m,F⟩) : sourceCount xs≤2^n := by
  letI : Fintype (SatAssignments (clauseTally F)) := by
    unfold SatAssignments; exact Fintype.ofFinite _
  rw [sourceCount,h]
  change Nat.card (SatAssignments (clauseTally F))≤2^n
  rw [Nat.card_eq_fintype_card]
  exact assignment_count_le F

theorem fullProtocol_correct (xs : List Bool) (O : List Bool→List Unit)
    (hO : ∀ s∈(sourceRequests xs).requests,answerOK O s) :
    decodeBits (fullProtocol xs O).answer=sourceCount xs ∧
    (fullProtocol xs O).ticks≤fullBudget xs.length := by
  let B := primeBound xs.length
  let Q := 4*(B+1)+8*xs.length^2+16*xs.length+6
  let k := crtWidth B
  have hk : 0<k := by unfold k crtWidth; omega
  let s := sourceRequests xs
  let c := collect O s.requests
  have ht := (sourceRequests_exact xs).2.2.2.2
  have hc := answer_collect_bound xs O hO
  have hcol := collected_source xs O hO
  cases hd : sourceDecode xs with
  | none =>
    have hempty : c.pairs=[] := by
      change (collect O (sourceRequests xs).requests).pairs=[]; rw [hcol]; simp [requestList,hd]
    refine ⟨?_,?_⟩
    · change decodeBits (reconstruct k c.pairs).answer=sourceCount xs
      rw [hempty]; simp [reconstruct,zeroReg_decode,sourceCount,hd]
    · change s.ticks+c.ticks+(reconstruct k c.pairs).ticks≤fullBudget xs.length
      rw [hempty]; simp only [reconstruct]
      change s.ticks≤protocolBudget xs.length at ht
      change c.ticks≤(B+1)*4*(Q+B+B+1)+1 at hc
      change s.ticks+c.ticks+(2*k+2)≤protocolBudget xs.length+(B+1)*4*(Q+B+B+1)+1+(B+1)*stageBudget B k+2*k+2
      omega
  | some inst =>
    rcases inst with ⟨n,m,F⟩
    have hns := sourceDecode_size _ _ _ _ hd
    have hB : primeBound n≤B := primeBound_mono (by omega)
    let ps := oddPrimeList n
    let residue := fun p : Nat=>acceptedCount 2 (reduction xs)%p
    have hcol' : c.pairs=residueInput ps residue := by
      change (collect O (sourceRequests xs).requests).pairs=_
      rw [hcol,requestList,hd]
      simp [residueInput,ps,residue,List.map_map,Function.comp_def]
    have hlen : ps.length≤B+1 := by
      have h := List.length_filter_le (fun p : Nat => decide (p.Prime∧p≠2)) (List.range (primeBound n+1))
      rw [List.length_range] at h
      exact h.trans (Nat.add_le_add_right hB 1)
    have hpr : ∀ p∈ps,p.Prime ∧ p≤B ∧ residue p<p := by
      intro p hp
      simp [ps,oddPrimeList] at hp
      exact ⟨hp.2.1,(show p≤primeBound n by omega).trans hB,Nat.mod_lt _ hp.2.1.pos⟩
    have hb : ps.prod<2^k := CRT_product_bitbound ps B hlen (fun p hp=>(hpr p hp).2.1)
    obtain ⟨_,_,_,ha,hcrtCost⟩ := reconstruct_exact k B ps residue hk (oddPrimeList_nodup n) hpr hb
    have hres : ∀ p∈oddPrimeList n,residue p=sourceCount xs%p := by
      intro p _
      simp [residue,reduction_count_all xs 2 (by decide)]
    have hfinal := crtList_recovers_count n (sourceCount xs) (source_count_bound F xs hd) residue hres
    refine ⟨?_,?_⟩
    · change decodeBits (reconstruct k c.pairs).answer=sourceCount xs
      rw [hcol',ha]; exact hfinal
    · change s.ticks+c.ticks+(reconstruct k c.pairs).ticks≤fullBudget xs.length
      rw [hcol']
      change s.ticks≤protocolBudget xs.length at ht
      change c.ticks≤(B+1)*4*(Q+B+B+1)+1 at hc
      change s.ticks+c.ticks+(reconstruct k (residueInput ps residue)).ticks≤
        protocolBudget xs.length+(B+1)*4*(Q+B+B+1)+1+(B+1)*stageBudget B k+2*k+2
      have ht' := Nat.mul_le_mul_right (stageBudget B k) hlen
      omega

#print axioms collected_source
#print axioms answer_collect_bound
#print axioms source_count_bound
#print axioms fullProtocol_correct
end ATG.PaperIVFullOracleProtocol1091
