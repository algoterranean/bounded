import ReadbackTransport3428
namespace ATG.PAResearch.D3428
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L2581 ATG.PAResearch.L3245
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404 ATG.PAResearch.D3420 ATG.PAResearch.Z3419
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxRecDepth 15000
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

include P in
theorem orderedSearchFirst3428(q b n T Z e W V F:A.α)(a v:Bool)
    (hZ:leP A Z T)
    (hW:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (firstSearchRecord3420 a))
    (hV:Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (firstSearchRecord3420 v)):
    Z=T∧a=v:=by
  obtain ⟨hWT,⟨_,hlW⟩,hfW⟩:=(firstSearchRecordExact3420 A P q b n T e W F a).mp hW
  obtain ⟨hVT,⟨_,hlV⟩,hfV⟩:=(firstSearchRecordExact3420 A P q b n Z e V F v).mp hV
  have hWP:=prefixFromSearchTrace3420 A P q b n T e W F hWT
  have hVP:=prefixFromSearchTrace3420 A P q b n Z e V F hVT
  have same:=searchCropTraceUnique3419 A P q b n T Z e W V F hZ hWP hVP Z (le_refl A C _)
  have hq:leP A q (sc M q):=add_ge_left A _ _
  have hv:leP A (if v then q else sc M q) (sc M q):=by cases v;exact le_refl A C _;exact hq
  have hw:=(same.state _ hv).mp hfV
  have he:Z=T:=by
    rcases (le_lt_or_eq A C _ _).mp hZ with hlt|he
    · exact False.elim (by cases v;exact (hlW Z hlt).2 hw;exact (hlW Z hlt).1 hw)
    · exact he
  subst Z
  refine ⟨rfl,?_⟩
  obtain ⟨s,_,hb⟩:=(hWP.shape T (le_refl A C _)).1
  have ha:leP A (if a then q else sc M q) (sc M q):=by cases a;exact le_refl A C _;exact hq
  have eq:=((hb _ ha).mp hfW).trans ((hb _ hv).mp hw).symm
  cases a <;> cases v <;> try rfl
  · exact False.elim (((strictPA3085 A P _ _).mpr (lt_self_succ A C q)).2 (by rw [←scEq3005 A P];exact eq.symm))
  · exact False.elim (((strictPA3085 A P _ _).mpr (lt_self_succ A C q)).2 (by rw [←scEq3005 A P];exact eq))

include P in
theorem orderedSearchPayload3428(q b n T Z e W V F l w l' w':A.α)(a v:Bool)
    (hZ:leP A Z T)
    (hW:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (firstSearchRecord3420 a))
    (hV:Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (firstSearchRecord3420 v))
    (R:SearchReadback3428 A P q b n T T W l w)(S:SearchReadback3428 A P q b n Z Z V l' w'):
    Z=T∧a=v∧l=l'∧w=w':=by
  obtain ⟨he,hSign⟩:=orderedSearchFirst3428 A P q b n T Z e W V F a v hZ hW hV
  subst Z
  have hWP:=prefixFromSearchTrace3420 A P q b n T e W F ((firstSearchRecordExact3420 A P q b n T e W F a).mp hW).1
  have hVP:=prefixFromSearchTrace3420 A P q b n T e V F ((firstSearchRecordExact3420 A P q b n T e V F v).mp hV).1
  have same:=searchCropTraceUnique3419 A P q b n T T e W V F (le_refl A C _) hWP hVP T (le_refl A C _)
  have S':SearchReadback3428 A P q b n T T W l' w':=readbackUncrop3428 A P q b n T T T W V l' w' (le_refl A C _) same S
  have hh:=searchReadbackUnique3428 A P q b n T T W l w l' w' (hWP.shape T (le_refl A C _)).2.2.2 R S'
  exact ⟨rfl,hSign,hh⟩

include P in
theorem searchPayloadFunctional3428(q b n T Z e W V F l w l' w':A.α)(a v:Bool)
    (hW:Eval M (stepEnvI M q b n T A.zero A.zero) (stringsI M e W F) (firstSearchRecord3420 a))
    (hV:Eval M (stepEnvI M q b n Z A.zero A.zero) (stringsI M e V F) (firstSearchRecord3420 v))
    (R:SearchReadback3428 A P q b n T T W l w)(S:SearchReadback3428 A P q b n Z Z V l' w'):
    Z=T∧a=v∧l=l'∧w=w':=by
  rcases le_total A C Z T with hz|hz
  · exact orderedSearchPayload3428 A P q b n T Z e W V F l w l' w' a v hz hW hV R S
  · obtain ⟨he,hsg,hl,hw⟩:=orderedSearchPayload3428 A P q b n Z T e V W F l' w' l w v a hz hV hW S R
    exact ⟨he.symm,hsg.symm,hl.symm,hw.symm⟩

#print axioms orderedSearchFirst3428
#print axioms orderedSearchPayload3428
#print axioms searchPayloadFunctional3428
end ATG.PAResearch.D3428
