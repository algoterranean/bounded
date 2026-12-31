import ActualCleanup3555
import ActualReverse3547
namespace ATG.PAResearch.Z3563
open ATG.PAResearch.Z3555
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def copyCleanupTime3563(start L:A.α):A.α:=cleanTime3555 A (fullCopyTime3547 A start L) L
include P in
theorem copyCleanupTimeExact3563(start L:A.α):
 copyCleanupTime3563 A start L=A.add start (A.add (A.add (A.add (A.add (A.add L L) L) L) L) (num M 10)):=by
 unfold copyCleanupTime3563
 rw [cleanTimeExact3555 A P,fullCopyTimeExact3547 A P]
 have h:A.add (num M 4) (num M 6)=num M 10:=(numAdd2973 A P 4 6).symm
 rw [add_assoc A C start]
 rw [add_assoc A C (A.add L L)]
 rw [←add_assoc A C (num M 4)]
 rw [add_comm A C (num M 4) (A.add (A.add L L) L)]
 rw [add_assoc A C (A.add (A.add L L) L)]
 rw [h]
 simp only [←add_assoc A C]

-- Full actual prepared program copy + counter wipe + code rewind,
-- returning exact code tape and cleared numerical scratch at capBack.
include P in
theorem actualPreparedLoader3563(raw:List Bool)(n T start W F L p a:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hInit:Frame3370 A P (num M 2202) (num M 12) n T start (num M eend3539) W H0 V)
 (hPaid:leP A (copyCleanupTime3563 A start L) T)
 (h0:H0 A.zero=A.succ A.zero)(h3:H0 (num M 3)=A.zero)(hCap:H0 (num M 1)=A.succ a)
 (hCounter:∀idx,leP A idx L→V A.zero (A.succ idx)=(if (M).bit idx p then num M 1 else A.zero))
 (hMarked:(M).bit L p)(hRight:V A.zero (A.succ (A.succ L))=num M 2)
 (hLeft:V A.zero A.zero=num M 2)(hCodeLeft:V (num M 3) A.zero=num M 2)
 (hCopy:OCopyRows3539 raw)(hClean:OCleanupRows3555 raw):
 ∃Hf:A.α→A.α,∃Vf:A.α→A.α→A.α,
 Frame3370 A P (num M 2202) (num M 12) n T (copyCleanupTime3563 A start L) (num M capBack3555) W Hf Vf∧
 Hf A.zero=A.zero∧Hf (num M 3)=A.zero∧Hf (num M 1)=a∧Hf (num M 4)=A.succ (H0 (num M 4))∧
 (∀h,leP A h (A.succ (A.succ L))→Vf A.zero h=A.zero)∧
 (∀j h,j≠A.zero→j≠num M 3→Vf j h=V j h)∧
 Vf (num M 3) A.zero=num M 2∧Vf (num M 3) (A.succ L)=num M 2∧
 (∀j idx,ltP A j L→A.add j (A.succ idx)=L→Vf (num M 3) (A.succ j)=(if (M).bit idx p then num M 1 else A.zero)):=by
 let S:=fullCopyTime3547 A start L
 let Hb:=twoHeads3539 A P H0 L (A.succ A.zero)
 let Hc:=twoHeads3539 A P Hb A.zero L
 let Vc:=exitV3547 A P Hb V L
 have hCopyPaid:leP A S T:=by
   apply le_trans A C _ _ _ _ hPaid
   rw [copyCleanupTime3563,cleanTimeExact3555 A P]
   exact add_ge_left A _ _
 obtain ⟨hf,hCL,hCR,hPayload⟩:=actualFullCopy3547 A P raw n T start W F L p H0 V hTrace hInit hCopyPaid h0 h3 hCounter hMarked hRight hLeft hCodeLeft hCopy
 have h0c:Hc A.zero=A.zero:=by simp [Hc,twoHeads3539]
 have hn:num M 3≠A.zero:=by intro h;have he:=numInj2981 A P (show num M 3=num M 0 from h);omega
 have h3c:Hc (num M 3)=L:=by simp [Hc,twoHeads3539,hn]
 have hn1:num M 1≠A.zero:=by intro he;have hh:=numInj2981 A P (show num M 1=num M 0 from he);omega
 have hn4:num M 4≠A.zero:=by intro he;have hh:=numInj2981 A P (show num M 4=num M 0 from he);omega
 have h1c:Hc (num M 1)=A.succ a:=by simpa [Hc,Hb,twoHeads3539,numEq3370 A P,hn1] using hCap
 have h0v:∀h,Vc A.zero h=V A.zero h:=by
   intro h
   have he:¬Copied3547 A P A.zero h L:=fun h'=>hn h'.1.symm
   simp [Vc,exitV3547,copyV3539,revV3547,he,Ne.symm hn]
 have hBits:∀k,ltP A k (A.succ L)→∃tr:Nat,tr<2∧Vc A.zero (A.succ k)=num M tr:=by
   intro k hk
   rw [h0v,hCounter k ((lt_succ_le A C _ _).mp hk)]
   by_cases he:(M).bit k p
   · exact ⟨1,by decide,by simp [he]⟩
   · exact ⟨0,by decide,by simp [he,show num M 0=A.zero from rfl]⟩
 have hCode:∀h,ltP A A.zero h→leP A h L→∃tr:Nat,tr<2∧Vc (num M 3) h=num M tr:=by
   intro h hh hL
   have hne:h≠A.zero:=fun he=>lt_not_le A C _ _ hh (by rw [he];exact le_refl A C _)
   obtain ⟨j,he⟩:=(zero_or_succ A C h).resolve_left hne
   subst h
   have hj:ltP A j L:=(succ_le_lt A C _ _).mp hL
   obtain ⟨idx,hix⟩:=show ltP A j L from hj
   have hp:Vc (num M 3) (A.succ j)=(if (M).bit idx p then num M 1 else A.zero):=hPayload j idx hj hix
   rw [hp]
   by_cases he:(M).bit idx p
   · exact ⟨1,by decide,by simp [he]⟩
   · exact ⟨0,by decide,by simp [he,show num M 0=A.zero from rfl]⟩
 have hf':=actualCleanup3555 A P raw n T S W F L a Hc Vc hTrace hf hPaid h0c h3c h1c
   (by rw [h0v];exact hLeft) (by rw [h0v];exact hRight) hBits hCL hCode hClean
 let Hf:=atHead3555 A P (atHead3555 A P (atHead3555 A P (atHead3555 A P Hc 0 A.zero) 3 A.zero) 1 a) 4 (A.succ (Hc (num M 4)))
 let Vf:=cleanCounterV3555 A Vc (A.succ L)
 have h4c:Hc (num M 4)=H0 (num M 4):=by simp [Hc,Hb,twoHeads3539,numEq3370 A P,hn4]
 have hv3:∀h,Vf (num M 3) h=Vc (num M 3) h:=by intro h;simp [Vf,cleanCounterV3555,hn]
 refine ⟨Hf,Vf,hf',?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · simp [Hf,atHead3555,numEq3370 A P,show num M 0=A.zero from rfl,Ne.symm hn1,Ne.symm hn4]
 · simp [Hf,atHead3555,numEq3370 A P]
 · simp [Hf,atHead3555,numEq3370 A P]
 · simp [Hf,atHead3555,numEq3370 A P,h4c]
 · intro h hh;simp [Vf,cleanCounterV3555,hh]
 · intro j h hj h3j
   have hnc:¬Copied3547 A P j h L:=fun hc=>h3j hc.1
   simp [Vf,cleanCounterV3555,hj,Vc,exitV3547,copyV3539,revV3547,hnc,h3j]
 · rw [hv3];exact hCL
 · rw [hv3];exact hCR
 · intro j idx hj he;rw [hv3];exact hPayload j idx hj he
#print axioms copyCleanupTimeExact3563
#print axioms actualPreparedLoader3563
end ATG.PAResearch.Z3563
