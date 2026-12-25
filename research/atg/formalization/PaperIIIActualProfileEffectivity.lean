import PaperIIIActualDirectedProfile
import LiteralAllProofEnumeration

namespace ATGPaperIIIActualMixedCut
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GuardedResourcePrograms
open ATGPaperIIIInterpreterGrant ATGPaperIIIInterpreterCode ATGPaperIIIGenericScanHost
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section

/-- The full interpreter's literal axiom codes are primitive recursive
    uniformly in the rational guard (the native code is fixed). -/
theorem godelBGrant_prim : Primrec (fun ad:Nat×Nat=>godelFull (BGrant ad.1 ad.2)) :=
  (tag2_prim 5).comp ((tag1_prim 0).comp godelGuard_prim)
    (Primrec.const (godelFull (.someS (.someS (.someS (.bounded
      (.and hostCheck (.and (fixedWordMatrix BMarked 1) (prefixCheck BCode)))))))))

/-- Search a c.e. theorem listing for a strictly larger actually proved
    grant. The witness may be at full index one. -/
def profileSearch (c:Nat.Partrec.Code) (G:Nat→Nat→FullFormula) (ad:Nat×Nat) (j:Nat) : Option Nat :=
  let uv:=j.unpair.1.unpair
  let k:=j.unpair.2.unpair
  if 0<uv.1 ∧ uv.1≤uv.2 ∧ ad.1*uv.2<uv.1*ad.2 ∧
    Nat.Partrec.Code.evaln k.1 c k.2=some (godelFull (G uv.1 uv.2))
  then some 0 else none

theorem profileSearch_prim (c:Nat.Partrec.Code) (G:Nat→Nat→FullFormula)
    (hG:Primrec (fun ad:Nat×Nat=>godelFull (G ad.1 ad.2))) : Primrec₂ (profileSearch c G) := by
  let ctx := (Nat×Nat)×Nat
  have had : Primrec (@Prod.fst (Nat×Nat) Nat) := Primrec.fst
  have hj : Primrec (@Prod.snd (Nat×Nat) Nat) := Primrec.snd
  have hpair := Primrec.unpair.comp hj
  have huv : Primrec (fun x : ctx=>x.2.unpair.1.unpair) := Primrec.unpair.comp (Primrec.fst.comp hpair)
  have hk : Primrec (fun x : ctx=>x.2.unpair.2.unpair) := Primrec.unpair.comp (Primrec.snd.comp hpair)
  have hp := Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp huv)
  have hle := Primrec.nat_le.comp (Primrec.fst.comp huv) (Primrec.snd.comp huv)
  have hlt := Primrec.nat_lt.comp (Primrec.nat_mul.comp (Primrec.fst.comp had) (Primrec.snd.comp huv))
    (Primrec.nat_mul.comp (Primrec.fst.comp huv) (Primrec.snd.comp had))
  have he := Nat.Partrec.Code.primrec_evaln.comp
    (((Primrec.fst.comp hk).pair (Primrec.const c)).pair (Primrec.snd.comp hk))
  have hcode := Primrec.option_some.comp (hG.comp huv)
  exact Primrec.ite (hp.and (hle.and (hlt.and (Primrec.eq.comp he hcode)))) (Primrec.const _) (Primrec.const _)

theorem profileSearch_dom (c:Nat.Partrec.Code) (G:Nat→Nat→FullFormula) (a d:Nat) :
    (Nat.rfindOpt (profileSearch c G (a,d))).Dom ↔ ∃ u v:Nat,0<u ∧ u≤v ∧ a*v<u*d ∧
      ∃ n,godelFull (G u v)∈c.eval n := by
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨j,w,hw⟩
    unfold profileSearch at hw
    dsimp only at hw
    split at hw
    · rename_i h
      exact ⟨_,_,h.1,h.2.1,h.2.2.1,_,Nat.Partrec.Code.evaln_complete.mpr ⟨_,h.2.2.2⟩⟩
    · simp at hw
  · rintro ⟨u,v,hu,huv,hlt,n,hn⟩
    obtain ⟨k,hk⟩:=Nat.Partrec.Code.evaln_complete.mp hn
    exact ⟨Nat.pair (Nat.pair u v) (Nat.pair k n),0,by
      simp [profileSearch,Nat.unpair_pair,hu,huv,hlt,show Nat.Partrec.Code.evaln k c n=some (godelFull (G u v)) from Option.mem_def.mp hk]⟩

/-- Necessity of c.e. strict actual cuts from an effective listing of all
    literal theorems. It is robust at rational equality boundaries. -/
theorem actualCut_ce_of_enum (T:Theory) (G:Nat→Nat→FullFormula)
    (hG:Primrec (fun ad:Nat×Nat=>godelFull (G ad.1 ad.2))) (hT:GodelEnumerable (allTheorems T)) :
    CEParetoCut (actualCut T G) := by
  obtain ⟨c,hc⟩:=hT
  refine ⟨fun ad=>Nat.rfindOpt (profileSearch c G ad),
    Partrec.rfindOpt (profileSearch_prim c G hG).to_comp,?_⟩
  intro a d ha had
  have hd:0<d:=ha.trans had
  change (Nat.rfindOpt (profileSearch c G (a,d))).Dom ↔ rate a d<actualCut T G
  rw [profileSearch_dom]
  constructor
  · rintro ⟨u,v,hu,huv,hlt,hp⟩
    have hv:0<v:=hu.trans_le huv
    have hprov:Provable T (G u v):=(hc _).mpr hp
    have H:rate u v≤actualCut T G:=le_csSup (provedRates_bdd T G)
      (Or.inr ⟨u,v,hu,huv,rfl,hprov⟩)
    exact ((rate_lt_iff hd hv).mpr hlt).trans_le H
  · intro h
    obtain ⟨x,hx,hx'⟩:=exists_lt_of_lt_csSup (provedRates_nonempty T G) h
    rcases hx with rfl|⟨u,v,hu,huv,rfl,hp⟩
    · exact False.elim (not_lt_of_ge (rate_pos ha hd).le hx')
    · exact ⟨u,v,hu,huv,(rate_lt_iff hd (hu.trans_le huv)).mp hx',(hc _).mp hp⟩

theorem profile_ce_of_axioms (T:Theory) (hT:GodelEnumerable T) :
    (∀ r,CEParetoCut (profileMod T r)) ∧ CEParetoCut (profileB T) := by
  have H:=actual_all_syntactic_enum T hT
  exact ⟨fun r=>actualCut_ce_of_enum T (fun a d=>guardedNativeGrant a d r) (godelGrant_prim r) H,
    actualCut_ce_of_enum T BGrant godelBGrant_prim H⟩

theorem finitePrime_profile_ce_necessary (P:Finset Nat) (s:Nat→ℝ) (b:ℝ)
    (T:Theory) (hT:GodelEnumerable T)
    (hEq:∀ z,Provable T z↔Provable (finitePrimeCut P s b) z) :
    (∀ r,CEParetoCut (profileMod (finitePrimeCut P s b) r)) ∧ CEParetoCut (profileB (finitePrimeCut P s b)) := by
  have he₁:∀ r,profileMod T r=profileMod (finitePrimeCut P s b) r := fun r=>
    le_antisymm (profileMod_mono (fun z=>(hEq z).mp) r) (profileMod_mono (fun z=>(hEq z).mpr) r)
  have he₂:profileB T=profileB (finitePrimeCut P s b) :=
    le_antisymm (profileB_mono (fun z=>(hEq z).mp)) (profileB_mono (fun z=>(hEq z).mpr))
  have H:=profile_ce_of_axioms T hT
  exact ⟨fun r=>he₁ r ▸ H.1 r,he₂ ▸ H.2⟩

end
end ATGPaperIIIActualMixedCut

#print axioms ATGPaperIIIActualMixedCut.godelBGrant_prim
#print axioms ATGPaperIIIActualMixedCut.profileSearch_prim
#print axioms ATGPaperIIIActualMixedCut.profileSearch_dom
#print axioms ATGPaperIIIActualMixedCut.actualCut_ce_of_enum
#print axioms ATGPaperIIIActualMixedCut.profile_ce_of_axioms
#print axioms ATGPaperIIIActualMixedCut.finitePrime_profile_ce_necessary
