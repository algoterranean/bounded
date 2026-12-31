import GridSyntax3507
namespace ATG.PAResearch.Z3507
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.D3452 ATG.PAResearch.D3468
open ATG.PAResearch.A3377 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def readTrit3507(W addr:A.α):A.α:=
 if (M).bit addr W then num M 2 else if (M).bit (sc M addr) W then num M 1 else A.zero

include P in
theorem readTritExact3507(W addr v:A.α)(hv:pairAtI M W addr v):
 readTrit3507 A P W addr=v:=by
 rcases hv with ⟨rfl,hH,hL⟩|⟨rfl,hH,hL⟩|⟨rfl,hH,hL⟩
 · simp [readTrit3507,hH,hL];rfl
 · simp [readTrit3507,hH,hL];exact zero_add A C _
 · simp [readTrit3507,hH,hL]

-- The actual scratch lane is read from packed history bits. Beyond the
-- paid target horizon the canonical read is zero. GridPacked guarantees
-- both delimiters already lie inside it.
noncomputable def scratchRead3507(Qw Bw Nw Tw row W p:A.α):A.α:=
 if leP A p Tw then readTrit3507 A P W (sCellAt M Qw Bw Nw Tw row A.zero p) else A.zero

include P in
theorem scratchReadExact3507(Qw Bw Nw Tw row W p v:A.α)
 (hp:leP A p Tw)(hpair:pairAtI M W (sCellAt M Qw Bw Nw Tw row A.zero p) v):
 scratchRead3507 A P Qw Bw Nw Tw row W p=v:=by
 simp [scratchRead3507,hp,readTritExact3507 A P _ _ _ hpair]

-- Literal GridPacked suffices to recover the genuine scratch function
-- and all-model GridMatches for external local physical lemmas; actual
-- pair values are proved for every paid p by exact grid cover.
include P in
theorem packedGridReify3507(q b n T i Z Qw Bw Nw Tw row W cols:A.α)
 (hp:GridPacked3507 A P q b n T i Z Qw Bw Nw Tw row W cols):
 GridMatches3452 A P q b n T i Z cols (scratchRead3507 A P Qw Bw Nw Tw row W)∧
 (∀p,leP A p Tw→pairAtI M W (sCellAt M Qw Bw Nw Tw row A.zero p)
   (scratchRead3507 A P Qw Bw Nw Tw row W p)):=by
 obtain ⟨hEnd,hleft,hright,htracks,htail⟩:=hp
 let V:=scratchRead3507 A P Qw Bw Nw Tw row W
 have h0:V A.zero=num M 2:=scratchReadExact3507 A P _ _ _ _ _ _ _ _ (zero_le A C _) hleft
 have hright':V (gridEnd3452 A P cols)=num M 2:=scratchReadExact3507 A P _ _ _ _ _ _ _ _ hEnd hright
 have htr(c:A.α)(j:Nat)(hc:ltP A c cols)(hj:j<5):
   V (gridPos3452 A P c j 0)=bitTrit3452 A P ((M).bit (cellAtI M q b n T i (num M j) c) Z)∧
   V (gridPos3452 A P c j 1)=bitTrit3452 A P ((M).bit (sc M (cellAtI M q b n T i (num M j) c)) Z)∧
   V (gridPos3452 A P c j 2)=bitTrit3452 A P ((M).bit (headAtI M q b n T i (num M j) c) Z):=by
   obtain ⟨h0,h1,h2⟩:=htracks c j hc hj
   have hpaid(p:Nat)(h:p<3):leP A (gridPos3452 A P c j p) Tw:=
     lt_le A _ _ (lt_le_trans A C _ _ _ (gridPosBound3452 A P c cols j p hc hj h).2 hEnd)
   exact ⟨scratchReadExact3507 A P _ _ _ _ _ _ _ _ (hpaid 0 (by decide)) h0,
      scratchReadExact3507 A P _ _ _ _ _ _ _ _ (hpaid 1 (by decide)) h1,
      scratchReadExact3507 A P _ _ _ _ _ _ _ _ (hpaid 2 (by decide)) h2⟩
 refine ⟨⟨h0,hright',htr,?_⟩,?_⟩
 · intro p hlt
   by_cases hpay:leP A p Tw
   · exact scratchReadExact3507 A P _ _ _ _ _ _ _ _ hpay (htail p hpay hlt)
   · simp [V,scratchRead3507,hpay]
 · intro p hpay
   change pairAtI M W (sCellAt M Qw Bw Nw Tw row A.zero p) (V p)
   by_cases hz:p=A.zero
   · subst p;rw [h0];exact hleft
   by_cases he:p=gridEnd3452 A P cols
   · subst p;rw [hright'];exact hright
   by_cases hb:ltP A (gridEnd3452 A P cols) p
   · have he:V p=A.zero:=scratchReadExact3507 A P _ _ _ _ _ _ _ _ hpay (htail p hpay hb)
     rw [he]
     exact htail p hpay hb
   · have hlt:ltP A p (gridEnd3452 A P cols):=(strictPA3085 A P _ _).mp ⟨not_lt_le A C _ _ hb,he⟩
     have hp0:ltP A A.zero p:=(strictPA3085 A P _ _).mp ⟨zero_le A C _,Ne.symm hz⟩
     obtain ⟨c,j,k,hc,hj,hk,rfl⟩:=gridPosCover3452 A P cols p hp0 hlt
     obtain ⟨h0,h1,h2⟩:=htracks c j hc hj
     obtain ⟨v0,v1,v2⟩:=htr c j hc hj
     interval_cases k
     · rw [v0];exact h0
     · rw [v1];exact h1
     · rw [v2];exact h2

-- Conversely any actual physical grid frame provides the literal
-- packed scratch predicate. No extra assumption on source-grid symbols.
include P in
theorem frameGridPacked3507(q b n T i Z Qw Bw Nw Tw row W cols s ip:A.α)
 (H:A.α→A.α)(V:A.α→A.α→A.α)
 (hEnd:leP A (gridEnd3452 A P cols) Tw)
 (hg:GridMatches3452 A P q b n T i Z cols (V A.zero))
 (hf:SFrame A P Qw Bw Nw Tw row s ip W H V):
 GridPacked3507 A P q b n T i Z Qw Bw Nw Tw row W cols:=by
 have hp:∀p,leP A p Tw→pairAtI M W (sCellAt M Qw Bw Nw Tw row A.zero p) (V A.zero p):=
   (hf.2.2 A.zero (numeralLt A P 0 2 (by decide))).2.2
 refine ⟨hEnd,by rw [←hg.1];exact hp _ (zero_le A C _),by rw [←hg.2.1];exact hp _ hEnd,?_,?_⟩
 · intro c j hc hj
   obtain ⟨h0,h1,h2⟩:=hg.2.2.1 c j hc hj
   have hpay(p:Nat)(h:p<3):leP A (gridPos3452 A P c j p) Tw:=
     lt_le A _ _ (lt_le_trans A C _ _ _ (gridPosBound3452 A P c cols j p hc hj h).2 hEnd)
   refine ⟨?_,?_,?_⟩
   · rw [←h0];exact hp _ (hpay 0 (by decide))
   · rw [←h1];exact hp _ (hpay 1 (by decide))
   · rw [←h2];exact hp _ (hpay 2 (by decide))
 · intro p hpay hlt
   simpa only [hg.2.2.2 p hlt] using hp p hpay

#print axioms readTritExact3507
#print axioms scratchReadExact3507
#print axioms packedGridReify3507
#print axioms frameGridPacked3507
end ATG.PAResearch.Z3507
