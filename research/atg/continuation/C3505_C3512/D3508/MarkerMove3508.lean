import Scratch3508
import ReadBudget3492
namespace ATG.PAResearch.D3508
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.D3492 ATG.PAResearch.D3500
open ATG.TwoSorted
open scoped Classical
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)(WD:WriteData3500 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def markPatch3508(V:A.α→A.α→A.α)(old new:A.α)(r:Nat):A.α→A.α→A.α:=
  patchScratch3468 A (patchScratch3468 A V (gridPos3452 A P old r 2) A.zero) (gridPos3452 A P new r 2) (num M 1)
include P in
theorem stepPaid3508(t T:A.α)(n cap:Nat)(hn:n+1≤cap)
    (h:leP A (A.add t (num M cap)) T):
    leP A (A.add (sc M t) (num M n)) T:=by
  rw [scEq3005 A P,succ_add A C,←(C).addS,←numSucc2973 A P]
  exact le_trans A C _ _ _ (add_mono_left A C _ _ _ (numMono2965 A P _ _ hn)) h

include P in
theorem stepBudget3508(t:A.α)(n cap:Nat)(hn:n+1≤cap):
    leP A (A.add (sc M t) (num M n)) (A.add t (num M cap)):=
  stepPaid3508 A P t _ n cap hn (le_refl A C _)

include P in
theorem markerPredZero3508(r:Nat):
    gridPos3452 A P A.zero r 1=num M (3*r+2)∧gridPos3452 A P A.zero r 2=num M (3*r+3):=by
  constructor <;> unfold gridPos3452 <;> rw [(C).mul0,succ_add A C,zero_add A C] <;> exact (numSucc2973 A P _).symm

-- In an actually bounded scratch grid, a finite forward range within
-- a positive interior interval is binary; useful for physical
-- adjacency countdown with internal endpoints.
include P in
theorem binaryRange3508(cols base limit:A.α)(V:A.α→A.α→A.α)(k:Nat)
    (h:ScratchBounds3508 A P cols V)(hb:ltP A A.zero base)
    (hl:ltP A limit (gridEnd3452 A P cols))(he:A.add base (num M k)=limit):
    ∀j:Nat,j≤k→∃w:Nat,w<2∧V (num M 0) (A.add base (num M j))=num M w:=by
  intro j hj
  have hPos:ltP A A.zero (A.add base (num M j)):=lt_le_trans A C _ _ _ hb (add_ge_left A _ _)
  have hBound:ltP A (A.add base (num M j)) (gridEnd3452 A P cols):=le_lt_trans A C _ _ _ (he ▸ add_mono_left A C _ _ _ (numMono2965 A P j k hj)) hl
  rcases h.2.2.1 _ hPos hBound with h0|h1
  · exact ⟨0,by decide,h0⟩
  · exact ⟨1,by decide,h1⟩

-- Actual source-selected head motion with every possible branch.
-- Physical old and new marker coordinates are exact grid positions,
-- and the semantic move case is from actual source workI. All needed
-- scan/marker premises follow from the actual grid layout and unique
-- old marker, including true left-sentinel clamp.
include P in
theorem actualMarkerMove3508(t cols old new:A.α)(r m:Nat)(hr:r<5)(hm:m<3)
    (hOld:ltP A old cols)(hNew:ltP A new cols)
    (hPaid:leP A (A.add t (num M 32)) WD.D.T)
    (hBounds:ScratchBounds3508 A P cols WD.V)
    (hAction:pairAtI M WD.D.E (actionAtI M WD.D.q WD.D.b WD.rid (num M (6+r))) (num M m))
    (hCases:(m=0∧((old=A.zero∧new=A.zero)∨old=A.succ new))∨(m=1∧old=new)∨(m=2∧new=A.succ old))
    (hMarker:∀c,ltP A c cols→WD.V (num M 0) (gridPos3452 A P c r 2)=(if c=old then num M 1 else A.zero))
    (hf:wf3500 A P WD t 20 r (gridPos3452 A P old r 2)):
    ∃time,leP A time (A.add t (num M 32))∧
      writeFrame3492 A P WD.D WD.rid time 25 r (gridPos3452 A P new r 1) (markPatch3508 A P WD.V old new r):=by
  let po:=gridPos3452 A P old r 2
  let qo:=gridPos3452 A P old r 1
  let pn:=gridPos3452 A P new r 2
  let qn:=gridPos3452 A P new r 1
  have hpo:=gridPosBound3452 A P old cols r 2 hOld hr (by decide)
  have hpn:=gridPosBound3452 A P new cols r 2 hNew hr (by decide)
  have hqpo:A.succ qo=po:=(gridPosAdjacent3452 A P old r 1).symm
  have hqpn:A.succ qn=pn:=(gridPosAdjacent3452 A P new r 1).symm
  have hMarkerOld:WD.V (num M 0) po=num M 1:=by rw [hMarker old hOld,if_pos rfl]
  let W0:=patchData3500 A P WD po A.zero
  have hB0:ScratchBounds3508 A P cols W0.V:=scratchBinaryPatch3508 A P cols po 0 WD.V hBounds hpo.1 hpo.2 (by decide)
  have hMarkNew:W0.V (num M 0) pn=A.zero:=by
    by_cases he:new=old
    · have hh:pn=po:=by unfold pn po;rw [he]
      rw [hh];exact patchReadSame3508 A P WD.V po A.zero
    · have hne:pn≠po:=fun he'=>he (gridPosInject3452 A P new old r r 2 2 hr hr (by decide) (by decide) he').1
      change patchScratch3468 A WD.V po A.zero (num M 0) pn=A.zero
      rw [patchReadOther3508 A P WD.V po pn A.zero hne]
      rw [hMarker new hNew,if_neg he]
  have ht:=paidStep3460 A P t WD.D.T 0 32 (by decide) hPaid
  change ltP A (A.add t A.zero) WD.D.T at ht;rw [(C).add0] at ht
  rcases hCases with ⟨rfl,hclamp|hleft⟩|⟨rfl,hstay⟩|⟨rfl,hright⟩
  · -- true left clamp to original first-column marker
    obtain ⟨ho,hn⟩:=hclamp
    have f1:wf3500 A P W0 (sc M t) 21 (countdownSlot3500 r 0 14) qo:=by
      exact actualMoveStart3500 A P WD t po qo r 0 hr (by decide) ht hAction (Or.inl ⟨rfl,hqpo⟩) hf hMarkerOld
    have hqo:qo=num M (3*r+2):=by unfold qo;rw [ho];exact (markerPredZero3508 A P r).1
    have hpNew:pn=num M (3*r+3):=by unfold pn;rw [hn];exact (markerPredZero3508 A P r).2
    have hqn:qn=num M (3*r+2):=by unfold qn;rw [hn];exact (markerPredZero3508 A P r).1
    rw [hqo] at f1
    have hBin:∀j:Nat,0<j→j≤3*r+2→∃w:Nat,w<2∧W0.V (num M 0) (num M j)=num M w:=by
      intro j hj hj'
      have hPos:ltP A A.zero (num M j):=numeralLt A P 0 j hj
      have hlt:ltP A (num M j) (gridEnd3452 A P cols):=by
        apply lt_trans A C _ pn _ _ hpn.2
        rw [hpNew];exact numeralLt A P j (3*r+3) (by omega)
      rcases hB0.2.2.1 _ hPos hlt with h0|h1
      · exact ⟨0,by decide,h0⟩
      · exact ⟨1,by decide,h1⟩
    have hb:leP A (A.add (sc M t) (num M (2*(3*r+2)+3))) WD.D.T:=stepPaid3508 A P t _ _ 32 (by omega) hPaid
    have f2:=actualClampPath3500 A P W0 (sc M t) r hr hb (fun x _=>scratchLegal3508 A P cols _ hB0 x) hBin f1 hB0.1
      (by rwa [hpNew] at hMarkNew)
    have htime:=stepBudget3508 A P t (2*(3*r+2)+3) 32 (by omega)
    rw [←hqn,←hpNew] at f2
    exact ⟨_,htime,f2⟩
  · -- left move with true adjacent predecessor column
    have f1:wf3500 A P W0 (sc M t) 21 (countdownSlot3500 r 0 14) qo:=by
      exact actualMoveStart3500 A P WD t po qo r 0 hr (by decide) ht hAction (Or.inl ⟨rfl,hqpo⟩) hf hMarkerOld
    have hpo':po=A.add pn (num M 15):=by unfold po pn;rw [hleft];exact gridPosSuccessor3452 A P new r 2
    have hqo:qo=A.add pn (num M 14):=by
      apply (C).inj
      rw [hqpo,hpo',numSucc2973 A P 14,(C).addS]
    have hBin:∀j:Nat,0<j→j≤14→∃w:Nat,w<2∧W0.V (num M 0) (A.add pn (num M j))=num M w:=by
      intro j _ hj
      exact binaryRange3508 A P cols pn po W0.V 15 hB0 hpn.1 hpo.2 hpo'.symm j (by omega)
    have hBudget:=stepPaid3508 A P t _ 16 32 (by decide) hPaid
    rw [hqo] at f1
    have f2:=actualMoveLeft3500 A P W0 (sc M t) pn qn r hr hBudget hBin f1 hMarkNew hqpn
    exact ⟨_,stepBudget3508 A P t 16 32 (by decide),f2⟩
  · -- stationary source head: physical controller rewinds one step
    have f1:=actualMoveStart3500 A P WD t po qo r 1 hr (by decide) ht hAction (Or.inl ⟨rfl,hqpo⟩) hf hMarkerOld
    have he:pn=po:=by unfold pn po;rw [hstay]
    have he':qn=qo:=by unfold qn qo;rw [hstay]
    have hOut:markPatch3508 A P WD.V old new r=patchScratch3468 A WD.V po (num M 1):=by
      unfold markPatch3508
      change patchScratch3468 A (patchScratch3468 A WD.V po A.zero) pn (num M 1)=_
      rw [he,patchAtSame3508]
    have htime:leP A (sc M t) (A.add t (num M 32)):=by
      have h:=stepBudget3508 A P t 0 32 (by decide)
      change leP A (A.add (sc M t) A.zero) _ at h
      rw [(C).add0] at h;exact h
    refine ⟨_,htime,?_⟩
    change writeFrame3492 A P WD.D WD.rid (sc M t) 25 r qn (markPatch3508 A P WD.V old new r)
    rw [he',hOut]
    exact f1
  · -- right move to next column including newly grown column
    have f1:wf3500 A P W0 (sc M t) 21 (countdownSlot3500 r 2 14) (A.succ po):=by
      exact actualMoveStart3500 A P WD t po (A.succ po) r 2 hr (by decide) ht hAction (Or.inr ⟨rfl,rfl⟩) hf hMarkerOld
    have hpn':pn=A.add po (num M 15):=by unfold pn po;rw [hright];exact gridPosSuccessor3452 A P old r 2
    have hAdj:A.add (A.succ po) (num M 14)=pn:=by
      rw [hpn',succ_add A C,numSucc2973 A P 14,(C).addS]
    have hBin:∀j:Nat,j<14→∃w:Nat,w<2∧W0.V (num M 0) (A.add (A.succ po) (num M j))=num M w:=by
      intro j hj
      exact binaryRange3508 A P cols (A.succ po) pn W0.V 14 hB0 (succ_pos A C po) hpn.2 hAdj j (by omega)
    have hBudget:=stepPaid3508 A P t _ 16 32 (by decide) hPaid
    have f2:=actualMoveRight3500 A P W0 (sc M t) (A.succ po) pn qn r hr hAdj hBudget hBin f1 hMarkNew hqpn
    exact ⟨_,stepBudget3508 A P t 16 32 (by decide),f2⟩

#print axioms stepPaid3508
#print axioms stepBudget3508
#print axioms markerPredZero3508
#print axioms binaryRange3508
#print axioms actualMarkerMove3508
end ATG.PAResearch.D3508
