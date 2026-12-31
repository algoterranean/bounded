import CapSyntax3563
namespace ATG.PAResearch.Z3563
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

noncomputable def capHeads3563(H0:A.α→A.α)(x y:A.α):A.α→A.α:=
 fun j=>if j=num M 1 then x else if j=num M 4 then y else H0 j
noncomputable def capV3563(V:A.α→A.α→A.α)(base k:A.α):A.α→A.α→A.α:=
 fun j p=>if CapWritten3563 A P j p base k then num M 1 else V j p
include P in
theorem capVPatch3563(V:A.α→A.α→A.α)(H0:A.α→A.α)(base k:A.α):
 laneV3555 A P (capHeads3563 A P H0 (A.succ k) (A.add base k)) (capV3563 A P V base k) 4 1 true=
 capV3563 A P V base (A.succ k):=by
 funext j p
 by_cases hj:j=num M 4
 · subst j
   have hne:num M 4≠num M 1:=by intro h;have hh:=numInj2981 A P h;omega
   by_cases hp:p=A.add base k
   · subst p
     have h:CapWritten3563 A P (num M 4) (A.add base k) base (A.succ k):=⟨rfl,add_ge_left A _ _,by rw [(C).addS];exact lt_self_succ A C _⟩
     simp [laneV3555,capHeads3563,capV3563,hne,h]
   · by_cases hb:leP A base p
     · by_cases hk:ltP A p (A.add base k)
       · have h:CapWritten3563 A P (num M 4) p base k:=⟨rfl,hb,hk⟩
         have h':CapWritten3563 A P (num M 4) p base (A.succ k):=⟨rfl,hb,by rw [(C).addS];exact lt_trans A C _ _ _ hk (lt_self_succ A C _)⟩
         simp [laneV3555,capHeads3563,capV3563,hne,h,h',hp]
       · have hn:¬ltP A p (A.add base (A.succ k)):=by
           rw [(C).addS];intro h
           rcases (le_lt_or_eq A C _ _).mp ((lt_succ_le A C _ _).mp h) with he|he
           · exact hk he
           · exact hp he
         simp [laneV3555,capHeads3563,capV3563,hne,hp,CapWritten3563,hb,hk,hn]
     · simp [laneV3555,capHeads3563,capV3563,hne,hp,CapWritten3563,hb]
 · simp [laneV3555,capV3563,CapWritten3563,hj]
include P in
theorem capVZero3563(V:A.α→A.α→A.α)(base:A.α):capV3563 A P V base A.zero=V:=by
 funext j p
 have h:¬CapWritten3563 A P j p base A.zero:=by
   intro hh;have hl:=hh.2.2;rw [(C).add0] at hl;exact lt_not_le A C _ _ hl hh.2.1
 simp [capV3563,h]

include P in
theorem capReify3563(q b n T start W base k:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3370 A P q b n T start (num M capCopy3563) W H0 V)
 (hShape:shapeI2997 M q b n T start W)(hp:CapPacket3563 A P q b n T start W base k):
 Frame3370 A P q b n T (A.add start k) (num M capCopy3563) W
   (capHeads3563 A P H0 (A.succ k) (A.add base k)) (capV3563 A P V base k):=by
 obtain ⟨hs,hi,h1,h1b,h4,h4b,hother,hcells⟩:=hp
 refine ⟨hs,hi,?_⟩
 intro j hj
 have hh:leP A (capHeads3563 A P H0 (A.succ k) (A.add base k) j) T∧
   (M).bit (headAtI M q b n T (A.add start k) j (capHeads3563 A P H0 (A.succ k) (A.add base k) j)) W:=by
   by_cases he:j=num M 1
   · subst j;simpa [capHeads3563] using And.intro h1 h1b
   · by_cases hf:j=num M 4
     · subst j;simpa [capHeads3563,he] using And.intro h4 h4b
     · obtain ⟨h,ht,hOld,hNew⟩:=hother j hj he hf
       obtain ⟨h0,h0b,_⟩:=hBase.2.2 j hj
       obtain ⟨_,_,_,hu⟩:=(hShape.2.2 j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj)).1
       have hEq:h=H0 j:=((hu h ht).mp hOld).trans ((hu (H0 j) h0).mp h0b).symm
       subst h;simpa [capHeads3563,he,hf] using And.intro ht hNew
 refine ⟨hh.1,hh.2,?_⟩
 intro p hpT
 have hc:=hcells j p hj hpT
 unfold CapCell3563 at hc
 by_cases he:CapWritten3563 A P j p base k
 · rw [if_pos he] at hc
   have hz:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (num M 1):=Or.inr (Or.inl ⟨oneNum3370 A P |>.symm,hc⟩)
   simpa [capV3563,he] using hz
 · rw [if_neg he] at hc
   have hOld:=(hBase.2.2 j hj).2.2 p hpT
   have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (V j p):=
     (pairTransport3245 A P W W _ _ _ hc.1 hc.2).mp hOld
   simpa [capV3563,he] using hNew
include P in
theorem oneBits3563(W adr:A.α)(hp:pairAtI M W adr (num M 1)):
 ¬(M).bit adr W∧(M).bit (sc M adr) W:=by
 rcases hp with h|h|h
 · have he:num M 1=num M 0:=h.1;have hh:=numInj2981 A P he;omega
 · exact h.2
 · have he:num M 1=num M 2:=h.1;have hh:=numInj2981 A P he;omega
include P in
theorem capRepack3563(q b n T start W base k:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hBase:Frame3370 A P q b n T start (num M capCopy3563) W H0 V)
 (hf:Frame3370 A P q b n T (A.add start k) (num M capCopy3563) W
   (capHeads3563 A P H0 (A.succ k) (A.add base k)) (capV3563 A P V base k)):
 CapPacket3563 A P q b n T start W base k:=by
 have h1:=hf.2.2 (num M 1) (tapeLt3370 A P 1 (by decide))
 have h4:=hf.2.2 (num M 4) (tapeLt3370 A P 4 (by decide))
 have h1':leP A (A.succ k) T∧(M).bit (headAtI M q b n T (A.add start k) (num M 1) (A.succ k)) W:=by
   simpa [capHeads3563] using And.intro h1.1 h1.2.1
 have h4':leP A (A.add base k) T∧(M).bit (headAtI M q b n T (A.add start k) (num M 4) (A.add base k)) W:=by
   simpa [capHeads3563,numEq3370 A P] using And.intro h4.1 h4.2.1
 refine ⟨hf.1,hf.2.1,h1'.1,h1'.2,h4'.1,h4'.2,?_,?_⟩
 · intro j hj he hg
   have ho:=hBase.2.2 j hj
   refine ⟨H0 j,ho.1,ho.2.1,?_⟩
   simpa [capHeads3563,he,hg] using (hf.2.2 j hj).2.1
 · intro j p hj hp
   unfold CapCell3563
   by_cases he:CapWritten3563 A P j p base k
   · rw [if_pos he]
     have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (num M 1):=by
       simpa [capV3563,he] using (hf.2.2 j hj).2.2 p hp
     exact oneBits3563 A P _ _ hNew
   · rw [if_neg he]
     have hOld:=(hBase.2.2 j hj).2.2 p hp
     have hNew:pairAtI M W (cellAtI M q b n T (A.add start k) j p) (V j p):=by
       simpa [capV3563,he] using (hf.2.2 j hj).2.2 p hp
     exact pairBits3269 A P W W _ _ _ hOld hNew

include P in
theorem capHeadMove3563(H0:A.α→A.α)(x y x' y':A.α)(m1 m4 j:Nat)
 (h1:moveI M x x' (num M m1))(h4:moveI M y y' (num M m4)):
 moveI M (capHeads3563 A P H0 x y (num M j)) (capHeads3563 A P H0 x' y' (num M j)) (num M (laneMoves3555 1 m1 4 m4 j)):=by
 by_cases he:j=1
 · subst j;simpa [capHeads3563,laneMoves3555] using h1
 · by_cases hf:j=4
   · subst j;simpa [capHeads3563,laneMoves3555,numEq3370 A P] using h4
   · simp only [capHeads3563,laneMoves3555,numEq3370 A P,he,hf,if_false]
     exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)

include P in
theorem actualCapCopy3563(raw:List Bool)(n T start W F a base:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3370 A P (num M 2202) (num M 12) n T start (num M capCopy3563) W H0 V)
 (hH1:H0 (num M 1)=A.succ A.zero)(hH4:H0 (num M 4)=base)
 (hEnd:leP A (A.add start a) T)
 (hRead:∀k,ltP A k a→V (num M 1) (A.succ k)=num M 1)
 (hTable:OCapRows3563 raw):
 Frame3370 A P (num M 2202) (num M 12) n T (A.add start a) (num M capCopy3563) W
   (capHeads3563 A P H0 (A.succ a) (A.add base a)) (capV3563 A P V base a):=by
 let q:=num M 2202
 let b:=num M 12
 let ρ:=capBoundEnv3563 A base q b n T start W a
 have hShape:=hTrace.shape start (le_trans A C _ _ _ (add_ge_left A _ _) hEnd)
 have he:capHeads3563 A P H0 (A.succ A.zero) base=H0:=by
   funext j;by_cases h1:j=num M 1
   · subst j;simp [capHeads3563,hH1]
   · by_cases h4:j=num M 4
     · subst j;simp [capHeads3563,h1,hH4]
     · simp [capHeads3563,h1,h4]
 have hf0:Frame3370 A P q b n T (A.add start A.zero) (num M capCopy3563) W
   (capHeads3563 A P H0 (A.succ A.zero) (A.add base A.zero)) (capV3563 A P V base A.zero):=by
   rw [(C).add0,(C).add0,he,capVZero3563 A P];exact hBase
 have hb:feval E (push A.zero ρ) capGuardD3563:=
   (capGuardExact3563 A P _ _ _ _ _ _ _ _ _).mpr (fun _=>capRepack3563 A P q b n T start W base A.zero H0 V hBase hf0)
 have hs(k:A.α)(h:feval E (push k ρ) capGuardD3563):feval E (push (A.succ k) ρ) capGuardD3563:=by
   apply (capGuardExact3563 A P _ _ _ _ _ _ _ _ _).mpr;intro hk
   have hlt:ltP A k a:=(succ_le_lt A C _ _).mp hk
   have hi:ltP A (A.add start k) T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ start hlt) hEnd
   have hp:=(capGuardExact3563 A P _ _ _ _ _ _ _ _ _).mp h (lt_le A _ _ hlt)
   have hf:=capReify3563 A P q b n T start W base k H0 V hBase hShape hp
   have hr:=hRead k hlt
   have hne:num M 1≠num M 4:=by intro h;have hh:=numInj2981 A P h;omega
   have hr':capV3563 A P V base k (num M 1) (capHeads3563 A P H0 (A.succ k) (A.add base k) (num M 1))=num M 1:=by
     simpa [capHeads3563,capV3563,CapWritten3563,hne] using hr
   have hm(x:A.α):moveI M x (A.succ x) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
   have hf':=laneStep3555 A P raw 2202 12 capCopy3563 1 1 capCopy3563 4 1 true (laneMoves3555 1 2 4 2)
     n T (A.add start k) W F _ (capHeads3563 A P H0 (A.succ (A.succ k)) (A.succ (A.add base k))) _
     (by decide) (by decide) (by decide) hTrace hi hf hr' hTable.2.2.1
     (fun j _=>capHeadMove3563 A P H0 _ _ _ _ 2 2 j (hm _) (hm _))
   rw [scEq3005 A P,←(C).addS,capVPatch3563 A P V H0 base k,←(C).addS] at hf'
   exact capRepack3563 A P q b n T start W base (A.succ k) H0 V hBase hf'
 have hp:=(capGuardExact3563 A P _ _ _ _ _ _ _ _ _).mp
   (expanded_induction A C capGuardD3563 ρ hb hs a) (le_refl A C _)
 exact capReify3563 A P q b n T start W base a H0 V hBase hShape hp
#print axioms capVPatch3563
#print axioms capVZero3563
#print axioms capReify3563
#print axioms oneBits3563
#print axioms capRepack3563
#print axioms capHeadMove3563
#print axioms actualCapCopy3563
end ATG.PAResearch.Z3563
