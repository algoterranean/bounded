import DestRunSyntax3595
namespace ATG.PAResearch.Z3595
open ATG.PAResearch.Z3563 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587 ATG.PAResearch.L3378
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555
open ATG.TwoSorted PaperI.NativeFormula
open Arithmetic (feval)
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "push" => Arithmetic.push

noncomputable def destHeads3595(H0:A.α→A.α)(x y:A.α):A.α→A.α:=
 fun j=>if j=num M 3 then x else if j=num M 4 then y else H0 j
include P in
theorem destRunReify3595(q b n T start W ip code base k:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3378 A P q b n T start (num M (destRead3595 0)) ip W H0 V)
 (hShape:shapeI2997 M q b n T start W)(hp:DestRunPacket3595 A P q b n T start W ip code base k):
 Frame3378 A P q b n T (pairPos3587 A start k) (num M (destRead3595 0)) ip W
   (destHeads3595 A P H0 (pairPos3587 A code k) (A.add base k)) (capV3563 A P V base k):=by
 obtain ⟨hs,hi,h1,h1b,h4,h4b,hother,hcells⟩:=hp
 refine ⟨hs,hi,?_⟩
 intro j hj
 have hh:leP A (destHeads3595 A P H0 (pairPos3587 A code k) (A.add base k) j) T∧
   (M).bit (headAtI M q b n T (pairPos3587 A start k) j (destHeads3595 A P H0 (pairPos3587 A code k) (A.add base k) j)) W:=by
   by_cases he:j=num M 3
   · subst j;simpa [destHeads3595] using And.intro h1 h1b
   · by_cases hf:j=num M 4
     · subst j;simpa [destHeads3595,he] using And.intro h4 h4b
     · obtain ⟨h,ht,hOld,hNew⟩:=hother j hj he hf
       obtain ⟨h0,h0b,_⟩:=hBase.2.2 j hj
       obtain ⟨_,_,_,hu⟩:=(hShape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
       have hEq:h=H0 j:=((hu h ht).mp hOld).trans ((hu (H0 j) h0).mp h0b).symm
       subst h;simpa [destHeads3595,he,hf] using And.intro ht hNew
 refine ⟨hh.1,hh.2,?_⟩
 intro p hpT
 have hc:=hcells j p hj hpT
 unfold DestRunCell3595 at hc
 by_cases he:CapWritten3563 A P j p base k
 · rw [if_pos he] at hc
   have hz:pairAtI M W (cellAtI M q b n T (pairPos3587 A start k) j p) (num M 1):=Or.inr (Or.inl ⟨oneNum3370 A P |>.symm,hc⟩)
   simpa [capV3563,he] using hz
 · rw [if_neg he] at hc
   have hOld:=(hBase.2.2 j hj).2.2 p hpT
   have hNew:pairAtI M W (cellAtI M q b n T (pairPos3587 A start k) j p) (V j p):=
     (pairTransport3245 A P W W _ _ _ hc.1 hc.2).mp hOld
   simpa [capV3563,he] using hNew
include P in
theorem oneBits3595(W adr:A.α)(hp:pairAtI M W adr (num M 1)):
 ¬(M).bit adr W∧(M).bit (sc M adr) W:=by
 rcases hp with h|h|h
 · have he:num M 1=num M 0:=h.1;have hh:=numInj2981 A P he;omega
 · exact h.2
 · have he:num M 1=num M 2:=h.1;have hh:=numInj2981 A P he;omega
include P in
theorem destRunRepack3595(q b n T start W ip code base k:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3378 A P q b n T start (num M (destRead3595 0)) ip W H0 V)
 (hf:Frame3378 A P q b n T (pairPos3587 A start k) (num M (destRead3595 0)) ip W
   (destHeads3595 A P H0 (pairPos3587 A code k) (A.add base k)) (capV3563 A P V base k)):
 DestRunPacket3595 A P q b n T start W ip code base k:=by
 have h1:=hf.2.2 (num M 3) (tapeLt3370 A P 3 (by decide))
 have h4:=hf.2.2 (num M 4) (tapeLt3370 A P 4 (by decide))
 have h1':leP A (pairPos3587 A code k) T∧(M).bit (headAtI M q b n T (pairPos3587 A start k) (num M 3) (pairPos3587 A code k)) W:=by
   simpa [destHeads3595] using And.intro h1.1 h1.2.1
 have h4':leP A (A.add base k) T∧(M).bit (headAtI M q b n T (pairPos3587 A start k) (num M 4) (A.add base k)) W:=by
   simpa [destHeads3595,numEq3370 A P] using And.intro h4.1 h4.2.1
 refine ⟨hf.1,hf.2.1,h1'.1,h1'.2,h4'.1,h4'.2,?_,?_⟩
 · intro j hj he hg
   have ho:=hBase.2.2 j hj
   refine ⟨H0 j,ho.1,ho.2.1,?_⟩
   simpa [destHeads3595,he,hg] using (hf.2.2 j hj).2.1
 · intro j p hj hp
   unfold DestRunCell3595
   by_cases he:CapWritten3563 A P j p base k
   · rw [if_pos he]
     have hNew:pairAtI M W (cellAtI M q b n T (pairPos3587 A start k) j p) (num M 1):=by
       simpa [capV3563,he] using (hf.2.2 j hj).2.2 p hp
     exact oneBits3595 A P _ _ hNew
   · rw [if_neg he]
     have hOld:=(hBase.2.2 j hj).2.2 p hp
     have hNew:pairAtI M W (cellAtI M q b n T (pairPos3587 A start k) j p) (V j p):=by
       simpa [capV3563,he] using (hf.2.2 j hj).2.2 p hp
     exact pairBits3269 A P W W _ _ _ hOld hNew

include P in
theorem destVPatch3595(V:A.α→A.α→A.α)(base k:A.α):
 destPatch3595 A P (capV3563 A P V base k) (A.add base k) 1=capV3563 A P V base (A.succ k):=by
 let H0:=fun _ : A.α=>A.zero
 have h:=capVPatch3563 A P V H0 base k
 have he:laneV3555 A P (capHeads3563 A P H0 (A.succ k) (A.add base k)) (capV3563 A P V base k) 4 1 true=
   destPatch3595 A P (capV3563 A P V base k) (A.add base k) 1:=by
   funext j p;by_cases hj:j=num M 4
   · subst j;simp [laneV3555,destPatch3595,capHeads3563,numEq3370 A P]
   · simp [laneV3555,destPatch3595,hj]
 rw [←he];exact h
include P in
theorem destHeadsPatch3595(H0:A.α→A.α)(p y p' y':A.α):
 atHead3555 A P (atHead3555 A P (destHeads3595 A P H0 p y) 3 p') 4 y'=
 destHeads3595 A P H0 p' y':=by
 funext j
 have h34:num M 3≠num M 4:=by intro h;have he:=numInj2981 A P h;omega
 by_cases h3:j=num M 3
 · subst j;simp [atHead3555,destHeads3595,h34]
 · by_cases h4:j=num M 4
   · subst j;simp [atHead3555,destHeads3595,Ne.symm h34]
   · simp [atHead3555,destHeads3595,h3,h4]

-- Literal PA induction writing a possibly nonstandard-length unary
-- live destination from actual selected expanded 01 source tokens.
include P in
theorem actualDestRun3595(raw:List Bool)(a0:Nat)(n T start ip W F code base d:A.α)
 (H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M (destRead3595 0)) ip W H0 V)
 (ha:a0≤3)(hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH3:H0 (num M 3)=code)(hH4:H0 (num M 4)=base)(hEnd:leP A (pairPos3587 A start d) T)
 (hRead:∀k,ltP A k d→V (num M 3) (pairPos3587 A code k)=num M 0∧
    V (num M 3) (A.succ (pairPos3587 A code k))=num M 1)
 (hRows:ODestRows3595 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (pairPos3587 A start d) (num M (destRead3595 0)) ip W
   (destHeads3595 A P H0 (pairPos3587 A code d) (A.add base d)) (capV3563 A P V base d):=by
 let q:=num M 2202
 let b:=num M 12
 let ρ:=destRunBoundEnv3595 A code base q b n T start W ip d
 have hStart:leP A start T:=by
   apply le_trans A C _ _ _ _ hEnd
   exact add_ge_left A _ _
 have hShape:=hTrace.shape start hStart
 have he:destHeads3595 A P H0 code base=H0:=by
   funext j;by_cases h3:j=num M 3
   · subst j;simp [destHeads3595,hH3]
   · by_cases h4:j=num M 4
     · subst j;simp [destHeads3595,h3,hH4]
     · simp [destHeads3595,h3,h4]
 have hf0:Frame3378 A P q b n T (pairPos3587 A start A.zero) (num M (destRead3595 0)) ip W
   (destHeads3595 A P H0 (pairPos3587 A code A.zero) (A.add base A.zero)) (capV3563 A P V base A.zero):=by
   rw [pairPosZero3587 A P,pairPosZero3587 A P,(C).add0,he,capVZero3563 A P];exact hBase
 have hb:feval E (push A.zero ρ) destRunGuardD3595:=
   (destRunGuardExact3595 A P _ _ _ _ _ _ _ _ _ _ _).mpr
     (fun _=>destRunRepack3595 A P q b n T start W ip code base A.zero H0 V hBase hf0)
 have hs(k:A.α)(h:feval E (push k ρ) destRunGuardD3595):feval E (push (A.succ k) ρ) destRunGuardD3595:=by
   apply (destRunGuardExact3595 A P _ _ _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k d:=(succ_le_lt A C _ _).mp hk
   have hPay:leP A (A.succ (A.succ (pairPos3587 A start k))) T:=by
     rw [←pairPosSucc3587 A P];exact le_trans A C _ _ _ (pairPosLe3587 A P start _ _ hk) hEnd
   have hp:=(destRunGuardExact3595 A P _ _ _ _ _ _ _ _ _ _ _).mp h (lt_le A _ _ hlt)
   have hf:=destRunReify3595 A P q b n T start W ip code base k H0 V hBase hShape hp
   obtain ⟨hr0,hr1⟩:=hRead k hlt
   have hne:num M 3≠num M 4:=by intro hh;have he:=numInj2981 A P hh;omega
   have hr0':capV3563 A P V base k (num M 3) (pairPos3587 A code k)=num M 0:=by
     simpa [capV3563,CapWritten3563,hne] using hr0
   have hr1':capV3563 A P V base k (num M 3) (A.succ (pairPos3587 A code k))=num M 1:=by
     simpa [capV3563,CapWritten3563,hne] using hr1
   have hm:moveI M (A.add base k) (A.succ (A.add base k)) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
   have hf':=actualDestToken3595 A P raw 0 a0 0 1 (destRead3595 0) 1 2 n T
     (pairPos3587 A start k) ip W F (pairPos3587 A code k) (A.add base k) (A.succ (A.add base k))
     (destHeads3595 A P H0 (pairPos3587 A code k) (A.add base k)) (capV3563 A P V base k)
     hTrace hf (by decide) ha (by decide) (by decide) hInput hIp hPay
     (by simp [destHeads3595]) (by simp [destHeads3595,numEq3370 A P]) hr0' hr1' hm hRows (hRows.2.1 a0 ha)
   rw [destHeadsPatch3595 A P,destVPatch3595 A P,←pairPosSucc3587 A P start k,←pairPosSucc3587 A P code k,←(C).addS] at hf'
   exact destRunRepack3595 A P q b n T start W ip code base (A.succ k) H0 V hBase hf'
 have hp:=(destRunGuardExact3595 A P _ _ _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C destRunGuardD3595 ρ hb hs d) (le_refl A C _)
 exact destRunReify3595 A P q b n T start W ip code base d H0 V hBase hShape hp
#print axioms destRunReify3595
#print axioms destRunRepack3595
#print axioms destVPatch3595
#print axioms destHeadsPatch3595
#print axioms actualDestRun3595
end ATG.PAResearch.Z3595
