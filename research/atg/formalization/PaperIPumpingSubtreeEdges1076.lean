import PaperIPumpingSubtreeMasks1076
import PaperIPumpingBoundary1076
namespace ATG.PaperIPumpingCardinal1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075 ATG.PaperIPumpingPartition1075
open ATG.PaperIPumpingParent1075 ATG.PaperIPumpingBoundary1076
open ATGPaperIIICNBarePow
noncomputable section
set_option maxHeartbeats 2500000

def edgeAddr (M:Model)(N r:M.Num)(side:Bool):M.Num:=if side then M.add N r else r
def sideField (side:Bool):Nat:=if side then 5 else 4

variable {M:Model}(F:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
include F HV ss

theorem edge_addr_range {N r:M.Num}(hr:strict M r N)(side:Bool):strict M (edgeAddr M N r side) (M.add N N):=by
  cases side
  · exact strict_le_trans F HV ss _ _ _ hr (F.B8 _ _)
  · exact add_strict_left F HV ss _ _ _ hr

theorem edge_addr_unique {N r s:M.Num}(hr:strict M r N)(hs:strict M s N)(a b:Bool)
    (h:edgeAddr M N r a=edgeAddr M N s b):r=s∧a=b:=by
  cases a <;> cases b
  · exact ⟨h,rfl⟩
  · change r=M.add N s at h
    exact False.elim (hr.2 (F.B7 _ _ hr.1 (h.symm ▸ F.B8 N s)))
  · change M.add N r=s at h
    exact False.elim (hs.2 (F.B7 _ _ hs.1 (h ▸ F.B8 N r)))
  · exact ⟨add_cancel_left F HV ss _ _ _ h,rfl⟩

theorem duplicate_side {N t:M.Num}{X:M.Str}(h:DuplicateMask M N t X):
    ∃ r,strict M r N∧M.bit r X∧∃ side,t=edgeAddr M N r side:=by
  rcases h with ⟨hr,hX⟩|⟨r,hr,he,hX⟩
  · exact ⟨t,hr,hX,false,rfl⟩
  · exact ⟨r,hr,hX,true,he⟩

theorem edge_side {N C t v:M.Num}{P:M.Str}(h:Edge M N C t v P):
    ∃ r,strict M r N∧∃ side,t=edgeAddr M N r side∧Field M C P r (sideField side) v:=by
  rcases h with ⟨ht,hF⟩|⟨r,hr,he,hF⟩
  · exact ⟨t,ht,false,rfl,hF⟩
  · exact ⟨r,hr,true,he,hF⟩

theorem edge_of_side {N C r v:M.Num}{P:M.Str}(hr:strict M r N)(side:Bool)
    (hF:Field M C P r (sideField side) v):Edge M N C (edgeAddr M N r side) v P:=by
  cases side
  · exact Or.inl ⟨hr,hF⟩
  · exact Or.inr ⟨r,hr,rfl,hF⟩

variable {q n N:M.Num}{P W T B:M.Str}(HC:Check M q n N P W T B)
include HC

theorem branch_child {p:M.Num}(hp:strict M p N)(hB:Field M (capM M q n N) P p 6 M.one)(side:Bool):
    ∃ v,strict M p v∧strict M v N∧Field M (capM M q n N) P p (sideField side) v∧
      Parent M (capM M q n N) P v p:=by
  rcases leaf_or_fork F HV ss HC hp with hL|⟨i,k,l,r,s,hFork,hPL,hPR,_,_,_,hLP,hRP⟩
  · exact False.elim ((one_positive F HV ss).2 (field_unique' F HV ss HC hp 6 (by decide) hL hB))
  · cases side
    · exact ⟨l,hPL,hFork.2.2.2.2.1,hFork.2.2.1,
      Or.inr ⟨by intro e; subst l; exact hPL.2 (F.B7 _ _ hPL.1 (F.B9 _)),hLP⟩⟩
    · exact ⟨r,hPR,hFork.2.2.2.2.2.1,hFork.2.2.2.1,
      Or.inr ⟨by intro e; subst r; exact hPR.2 (F.B7 _ _ hPR.1 (F.B9 _)),hRP⟩⟩

theorem branch_child_actual {p v:M.Num}(hp:strict M p N)(hB:Field M (capM M q n N) P p 6 M.one)
    (side:Bool)(hF:Field M (capM M q n N) P p (sideField side) v):
    strict M p v∧strict M v N∧Parent M (capM M q n N) P v p:=by
  obtain ⟨v',hPV,hVN,hF',hPar⟩:=branch_child F HV ss HC hp hB side
  have hs:sideField side≤6:=by cases side <;> decide
  have he:=field_unique' F HV ss HC hp (sideField side) hs hF hF'
  exact he.symm ▸ ⟨hPV,hVN,hPar⟩

theorem branch_same_child_side {p v:M.Num}(hp:strict M p N)(hB:Field M (capM M q n N) P p 6 M.one)
    (a b:Bool)(hA:Field M (capM M q n N) P p (sideField a) v)(hB':Field M (capM M q n N) P p (sideField b) v):
    a=b:=by
  rcases leaf_or_fork F HV ss HC hp with hL|⟨i,k,l,r,s,hFork,_,_,hne,_⟩
  · exact False.elim ((one_positive F HV ss).2 (field_unique' F HV ss HC hp 6 (by decide) hL hB))
  · cases a <;> cases b
    · rfl
    · exact False.elim (hne ((field_unique' F HV ss HC hp 4 (by decide) hFork.2.2.1 hA).trans
        (field_unique' F HV ss HC hp 5 (by decide) hB' hFork.2.2.2.1)))
    · exact False.elim (hne ((field_unique' F HV ss HC hp 4 (by decide) hFork.2.2.1 hB').trans
        (field_unique' F HV ss HC hp 5 (by decide) hA hFork.2.2.2.1)))
    · rfl

theorem subtree_edge_bijection (R:RUN M){rt lo hi:M.Num}{X Y Z E:M.Str}
    (hrt:strict M rt N)(hS:Span M (capM M q n N) P rt lo hi)
    (hX:∀ r,strict M r N→(M.bit r X↔Inside M (capM M q n N) P lo hi r∧Field M (capM M q n N) P r 6 M.one))
    (hY:∀ t,strict M t (M.add N N)→(M.bit t Y↔DuplicateMask M N t X))
    (hZ:∀ v,strict M v N→(M.bit v Z↔Inside M (capM M q n N) P lo hi v∧v≠rt))
    (hE:∀ t v,strict M t (M.add N N)→strict M v N→(row M N t v E↔Edge M N (capM M q n N) t v P)):
    MaskedBijection M (M.add N N) N Y Z E:=by
  let C:=capM M q n N
  have hGet (t v:M.Num)(ht:strict M t (M.add N N))(hYt:M.bit t Y)(hv:strict M v N)(hEdge:row M N t v E):
      ∃ p,strict M p N∧Inside M C P lo hi p∧Field M C P p 6 M.one∧
        ∃ side,t=edgeAddr M N p side∧Field M C P p (sideField side) v∧Parent M C P v p:=by
    obtain ⟨p,hp,hPX,side,hA⟩:=duplicate_side F HV ss ((hY t ht).mp hYt)
    obtain ⟨p',hp',side',hA',hF⟩:=edge_side F HV ss ((hE t v ht hv).mp hEdge)
    obtain ⟨h1,h2⟩:=edge_addr_unique F HV ss hp hp' side side' (hA.symm.trans hA')
    subst p';subst side'
    obtain ⟨hI,hB⟩:=(hX p hp).mp hPX
    exact ⟨p,hp,hI,hB,side,hA,hF,(branch_child_actual F HV ss HC hp hB side hF).2.2⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht hYt
    obtain ⟨p,hp,hPX,side,hA⟩:=duplicate_side F HV ss ((hY t ht).mp hYt)
    obtain ⟨hI,hB⟩:=(hX p hp).mp hPX
    obtain ⟨v,hPV,hVN,hF,hPar⟩:=branch_child F HV ss HC hp hB side
    have hV0:v≠M.zero:=by intro e; subst v; exact hPV.2 (F.B7 _ _ hPV.1 (F.B9 _))
    have hVIn:=child_inside F HV ss HC lo hi v p hVN hV0 hPar hI
    have hrtP:=inside_index F HV ss HC R rt p lo hi hrt hp hS hI
    have hVne:v≠rt:=fun e=>hPV.2 (F.B7 _ _ hPV.1 (e.symm ▸ hrtP))
    exact ⟨v,hVN,(hZ _ hVN).mpr ⟨hVIn,hVne⟩,
      (hE _ _ ht hVN).mpr (hA.symm ▸ edge_of_side F HV ss hp side hF)⟩
  · intro v hv hZv
    obtain ⟨hI,hne⟩:=(hZ _ hv).mp hZv
    have hrtV:=inside_index F HV ss HC R rt v lo hi hrt hv hS hI
    have hv0:v≠M.zero:=by intro e; subst v; exact hne (F.B7 _ _ (F.B9 _) hrtV)
    obtain ⟨p,hp,hPar⟩:=parent_total F HV ss HC v hv
    have hLink:ParentLink M C P v p:=(parent_nonroot F HV ss HC v p hv hv0 hPar).2
    have hpI:Inside M C P lo hi p:=by
      by_contra he
      exact hne (boundary_unique F HV ss HC R rt v p lo hi hrt hv hv0 hS hPar hI he)
    have hpX: M.bit p X:=(hX _ hp).mpr ⟨hpI,hLink.1⟩
    have helpful (side:Bool)(hf:Field M C P p (sideField side) v):
        ∃ t,strict M t (M.add N N)∧M.bit t Y∧row M N t v E:=by
      let t:=edgeAddr M N p side
      have ht:=edge_addr_range F HV ss hp side
      have hDup:DuplicateMask M N t X:=by
        cases side
        · exact Or.inl ⟨hp,hpX⟩
        · exact Or.inr ⟨p,hp,rfl,hpX⟩
      have hYt:M.bit t Y:=(hY _ ht).mpr hDup
      exact ⟨t,ht,hYt,(hE _ _ ht hv).mpr (edge_of_side F HV ss hp side hf)⟩
    rcases hLink.2 with hL|hR
    · exact helpful false hL
    · exact helpful true hR
  · intro t v w ht hYt hv hZv hw hZw hEV hEW
    obtain ⟨p,hp,hI,hB,a,hA,hF,hP⟩:=hGet t v ht hYt hv hEV
    obtain ⟨p',hp',hI',hB',b,hA',hF',hP'⟩:=hGet t w ht hYt hw hEW
    obtain ⟨he,he'⟩:=edge_addr_unique F HV ss hp hp' a b (hA.symm.trans hA')
    subst p';subst b
    exact field_unique' F HV ss HC hp (sideField a) (by cases a <;> decide) hF hF'
  · intro t t' v ht hYt ht' hYt' hv hZv hEV hEV'
    obtain ⟨p,hp,hI,hB,a,hA,hF,hP⟩:=hGet t v ht hYt hv hEV
    obtain ⟨p',hp',hI',hB',b,hA',hF',hP'⟩:=hGet t' v ht' hYt' hv hEV'
    have he:=parent_unique F HV ss HC v p p' hv hP hP'
    subst p'
    have he':=branch_same_child_side F HV ss HC hp hB a b hF hF'
    subst b
    exact hA.trans hA'.symm

#print axioms edge_addr_range
#print axioms edge_addr_unique
#print axioms duplicate_side
#print axioms edge_side
#print axioms edge_of_side
#print axioms branch_child
#print axioms branch_child_actual
#print axioms branch_same_child_side
#print axioms subtree_edge_bijection
end
end ATG.PaperIPumpingCardinal1076
