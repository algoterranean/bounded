import SigmaDual2621
import CheckExact2573
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2573 ATG.TwoSorted
set_option maxHeartbeats 1800000

def bounded_orD (a b o:PATerm):Bounded (orD a b o):=
  .or (.and (.or (.eq _ _) (.eq _ _)) (.eq _ _))
    (.and (.neg (.or (.eq _ _) (.eq _ _))) (.eq _ _))

def sigma_scanBody {f:DFormula} (hf:Sigma f):Sigma (scanBody f):=
  sigma_and (sigma_beta _ _ _ _) (sigma_dall _ (sigma_ex (sigma_ex (sigma_ex
    (sigma_and (sigma_and (sigma_subst _ hf) (sigma_and (sigma_beta _ _ _ _) (sigma_beta _ _ _ _)))
      (sigma_of_bounded (bounded_orD _ _ _)))))))

def sigma_scanGraph {f:DFormula} (hf:Sigma f):Sigma (scanGraphD f):=
  sigma_ex (sigma_ex (sigma_and (sigma_subst _ (sigma_scanBody hf)) (sigma_beta _ _ _ _)))

def sigma_negChild {f:DFormula} (hf:Sigma f):Sigma (negChild f):=
  sigma_ex (sigma_and (sigma_subst _ hf) (sigma_bool_bounded _ (.neg (.eq _ _))))

def sigma_quantD (all:Bool) (n s:TS) (t:NTerm) (o:PATerm) {child:DFormula} (hc:Sigma child):
    Sigma (quantD all n s t o child):=by
  cases all
  · exact sigma_ex (sigma_ex (sigma_and (sigma_and (sigma_term _ _ _ _) (sigma_subst _ (sigma_scanGraph hc)))
      (sigma_bool_bounded _ (.eq _ _))))
  · exact sigma_ex (sigma_ex (sigma_and (sigma_and (sigma_term _ _ _ _) (sigma_subst _ (sigma_scanGraph (sigma_negChild hc))))
      (sigma_bool_bounded _ (.neg (.eq _ _)))))

def bounded_opD (op:BoolOp) {p q:DFormula} (hp:Bounded p) (hq:Bounded q):Bounded (opD op p q):=
  match op with
  | .and=>.and hp hq
  | .or=>.or hp hq
  | .imp=>.imp hp hq

def sigma_binaryOpD (op:BoolOp) (o:PATerm) {a b:DFormula} (ha:Sigma a) (hb:Sigma b):Sigma (binaryOpD op o a b):=
  sigma_ex (sigma_ex (sigma_and (sigma_and ha hb)
    (sigma_bool_bounded _ (bounded_opD op (.eq _ _) (.eq _ _)))))

def sigma_checkD (n s:TS) (p:Formula) (o:PATerm):Sigma (checkD n s p o):=
  match p with
  | .falsum=>sigma_bool_bounded _ (.neg (.eq _ _))
  | .truth=>sigma_bool_bounded _ (.eq _ _)
  | .eq a b=>sigma_bool _ (sigma_cmp n s a b false) (sigma_cmp_neg n s a b false)
  | .le a b=>sigma_bool _ (sigma_cmp n s a b true) (sigma_cmp_neg n s a b true)
  | .strEq i j=>sigma_bool_bounded _ (.eq _ _)
  | .bit t j=>sigma_bool _ (sigma_termBit n s t j) (sigma_termBit_neg n s t j)
  | .not q=>sigma_ex (sigma_and (sigma_checkD _ _ q _) (sigma_bool_bounded _ (.neg (.eq _ _))))
  | .and p q=>sigma_binaryOpD _ _ (sigma_checkD _ _ p _) (sigma_checkD _ _ q _)
  | .or p q=>sigma_binaryOpD _ _ (sigma_checkD _ _ p _) (sigma_checkD _ _ q _)
  | .implies p q=>sigma_binaryOpD _ _ (sigma_checkD _ _ p _) (sigma_checkD _ _ q _)
  | .someLE t q=>sigma_quantD false n s t o (sigma_checkD _ _ q _)
  | .allLE t q=>sigma_quantD true n s t o (sigma_checkD _ _ q _)

def sigma_checkerGraph (f:Formula) (n s:TS):Sigma (checkerGraph f n s):=
  sigma_checkD _ _ f _

#print axioms sigma_scanGraph
#print axioms sigma_quantD
#print axioms sigma_checkD
#print axioms sigma_checkerGraph
end ATG.PAResearch.L2621
