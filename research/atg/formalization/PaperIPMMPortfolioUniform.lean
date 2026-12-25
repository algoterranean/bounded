import PaperIPMMNativeObstruction
import PaperIHardGeneratorBounds
import GuardedAdviceEnumerate

namespace PaperI.PMM
open PaperI.HardNative ATG.GuardedGateCompiler ATG.GuardedAdvicePrograms ATG.GuardedResourcePrograms
open ATG.GuardedAdviceEncoding ATG.GuardedAdviceEnumerate ATG.CoordinateResourcePrograms
open ATG.PaperII ATG.PaperII.RawParser PaperI.Native
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000

def staticLayout (t : Nat) := hardLayout t (fun _ _=>0)
def joinedLength (t : Nat) := (joined (staticLayout t)).length

theorem joined_length_uniform (t : Nat) (ht:3≤t) (G : Graph (widthN t) (heightK t)) :
    (joined (hardLayout t (graphNext G))).length=joinedLength t := by
  let L:=hardLayout t (graphNext G)
  have hf:=hardLayout_fits t ht (graphNext G) (fun j hj v hv=>graphNext_bound G j v hj hv)
  have hpos:0<widthN t:=Nat.pow_pos (by decide)
  have hstat:=hardLayout_fits t ht (fun _ _=>0) (fun _ _ _ _=>hpos)
  have he:(staticLayout t)=nextConst L 0:=rfl
  unfold joinedLength joined
  rw [List.length_append,List.length_append,marked_length,marked_length,←pathWire_exact L hf,←pathWire_exact (staticLayout t) hstat]
  simp only [List.length_map]
  rw [he,pathWire_edge_independent]
  rfl

theorem advicePortfolio_uniform (t : Nat) (G : Graph (widthN t) (heightK t))
    (H : Nat→Nat) (n r k : Nat) {c : Nat} (P : Fin c→AProgram) (a : Fin c→Nat→Nat) (v : Nat) :
    advicePortfolio (hardLayout t (graphNext G)) H n r k P a v=
      advicePortfolio (staticLayout t) H n r k P a v := by
  unfold advicePortfolio endpointPortfolio
  have hL:staticLayout t=nextConst (hardLayout t (graphNext G)) 0:=rfl
  rw [hL]
  congr 1

/-- All genuinely bounded advice values for every program in a finite
list are indexed by one fixed product, independent of matching graph. -/
def portfolioCount (c K r : Nat) := c*choiceCount K r
def portfolioCode {c : Nat} (P : Fin c→AProgram) (K r : Nat) (i : Fin (portfolioCount c K r)) : AProgram :=
  P ((pairIndex c (choiceCount K r)).symm i).1
def portfolioAdvice (c K r : Nat) (i : Fin (portfolioCount c K r)) : Nat→Nat :=
  choiceAt K r ((pairIndex c (choiceCount K r)).symm i).2.val

theorem portfolio_support {c : Nat} (P : Fin c→AProgram) (K r : Nat)
    (hk:∀ i,support (P i)≤K) (i : Fin (portfolioCount c K r)) : support (portfolioCode P K r i)≤K :=
  hk _

theorem portfolio_advice_bound (c K r : Nat) (i : Fin (portfolioCount c K r)) (j : Nat) :
    portfolioAdvice c K r i j≤T r:=choiceAt_bound _ _ _ _

theorem portfolio_covers {c : Nat} (P : Fin c→AProgram) (K r : Nat) (p : Fin c)
    (a : Nat→Nat) (ha:∀ j<K,a j≤T r) :
    ∃ i : Fin (portfolioCount c K r),portfolioCode P K r i=P p ∧ ∀ j<K,portfolioAdvice c K r i j=a j := by
  obtain ⟨i,hi,hc⟩:=choiceAt_complete K r a ha
  let ix : Fin (portfolioCount c K r):=pairIndex c (choiceCount K r) (p,⟨i,hi⟩)
  refine ⟨ix,?_,?_⟩
  · simp [portfolioCode,ix]
  · intro j hj
    simpa [portfolioAdvice,ix] using hc j hj

theorem finite_avoid_at {c : Nat} (P : Fin c→AProgram) (K t : Nat) (ht:3≤t)
    (hk:∀ i,support (P i)≤K) (H : Nat→Nat) (n : Nat)
    (hpack:packSize (joinedLength t) K≤n+2)
    (hno:¬∀ G : Graph (widthN t) (heightK t),∀ v,
      holds 1 (EdgeInput (widthN t) (graphNext G))
        (advicePortfolio (staticLayout t) H n (joinedLength t) K
          (portfolioCode P K (joinedLength t)) (portfolioAdvice c K (joinedLength t)) v.val)
        ↔Endpoint G (⟨0,Nat.pow_pos (by decide)⟩ : Fin (widthN t)) v) :
    ∃ G : Graph (widthN t) (heightK t),∀ p : Fin c,∀ a : Nat→Nat,(∀ j,a j≤T (joinedLength t))→
      verify (encodeCNF (pathCNF (hardLayout t (graphNext G))))
        (getS (runA 1 H n (joined (hardLayout t (graphNext G))) a (P p)))≠true := by
  by_contra! h
  apply hno
  intro G v
  obtain ⟨p,a,ha,hver⟩:=h G
  let L:=hardLayout t (graphNext G)
  have hfit:=hardLayout_fits t ht (graphNext G) (fun j hj v hv=>graphNext_bound G j v hj hv)
  obtain ⟨i,hi,hac⟩:=portfolio_covers P K (joinedLength t) p a (fun j _=>ha j)
  have hsame:=finite_support 1 H n (joined L) (portfolioAdvice c K (joinedLength t) i) a (P p)
    (fun j hj=>hac j (hj.trans_le (hk p)))
  have hcover : ∃ i : Fin (portfolioCount c K (joinedLength t)),
      verify (encodeCNF (pathCNF L))
        (getS (runA 1 H n (joined L) (portfolioAdvice c K (joinedLength t) i)
          (portfolioCode P K (joinedLength t) i)))=true := by
    refine ⟨i,?_⟩
    rwa [hi,hsame]
  have hport:=advicePortfolio_exact L hfit H n (joinedLength t) K
    (portfolioCode P K (joinedLength t)) (portfolioAdvice c K (joinedLength t)) v.val v.isLt
    (joined_length_uniform t ht G) (portfolio_support P K _ hk)
    (fun i j _=>portfolio_advice_bound c K _ i j) hpack hcover
  rw [←advicePortfolio_uniform t G H n (joinedLength t) K _ _ v.val]
  exact hport.trans (by rw [eq_comm];exact native_endpoint_eq t ht G v)

#print axioms joined_length_uniform
#print axioms advicePortfolio_uniform
#print axioms portfolio_support
#print axioms portfolio_advice_bound
#print axioms portfolio_covers
#print axioms finite_avoid_at
end
end PaperI.PMM
