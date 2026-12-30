import SigmaBase2621
import AlternativeD2549
namespace ATG.PAResearch.L2621
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2541 ATG.PAResearch.L2549 ATG.TwoSorted
set_option maxHeartbeats 1600000

def sbEq (x y:PATerm):Sigma (.eq x y):=sigma_of_bounded (.eq x y)
def sbLe (x y:PATerm):Sigma (dle x y):=sigma_of_bounded (.le x y)
def sbLt (x y:PATerm):Sigma (dlt x y):=sigma_of_bounded (.lt x y)

def sigma_rem (a b r:PATerm):Sigma (drem a b r):=
  sigma_and (sigma_ex (sbEq _ _)) (sbLt r b)

def sigma_beta (a b i x:PATerm):Sigma (dbeta a b i x):=sigma_rem _ _ _

def sigma_half (a b:PATerm):Sigma (halfD a b):=
  sigma_and (sbLe _ _) (sbLt _ _)

def sigma_divBody : Sigma divBody :=
  sigma_and (sigma_beta _ _ _ _) (sigma_dall _ (sigma_ex (sigma_ex
    (sigma_and (sigma_and (sigma_beta _ _ _ _) (sigma_beta _ _ _ _)) (sigma_half _ _)))))

def sigma_markedLength : Sigma markedLengthD :=
  sigma_ex (sigma_ex (sigma_and sigma_divBody (sigma_beta _ _ _ _)))

def sigma_markedBit : Sigma markedBitD :=
  sigma_ex (sigma_ex (sigma_and sigma_divBody
    (sigma_ex (sigma_and (sigma_beta _ _ _ _) (sigma_rem _ _ _)))))

def sigma_len (z k:PATerm):Sigma (lenD z k):=
  sigma_or (sigma_and (sbEq _ _) (sbEq _ _))
    (sigma_ex (sigma_and (sbEq _ _) (sigma_subst _ sigma_markedLength)))

def sigma_bit (z i:PATerm):Sigma (bitD z i):=sigma_subst _ sigma_markedBit

def sigma_divG : Sigma divG :=
  sigma_ex (sigma_ex (sigma_and sigma_divBody (sigma_beta _ _ _ _)))

def sigma_divAt (z i y:PATerm):Sigma (divAt z i y):=sigma_subst _ sigma_divG

def sigma_powGraph : Sigma powGraphD :=
  sigma_ex (sigma_ex (sigma_and
    (sigma_and (sigma_beta _ _ _ _) (sigma_dall _ (sigma_ex (sigma_ex
      (sigma_and (sigma_and (sigma_beta _ _ _ _) (sigma_beta _ _ _ _)) (sbEq _ _))))))
    (sigma_beta _ _ _ _)))

def sigma_powAt (b d y:PATerm):Sigma (powAt b d y):=sigma_subst _ sigma_powGraph

def sigma_term (n s:TS) (t:NTerm) (o:PATerm):Sigma (termD n s t o) :=
  match t with
  | .var _=>sbEq _ _
  | .zero=>sbEq _ _
  | .one=>sbEq _ _
  | .length _=>sigma_len _ _
  | .add a b=>sigma_ex (sigma_ex (sigma_and (sigma_and
      (sigma_term (lift2 n) (lift2 s) a _) (sigma_term (lift2 n) (lift2 s) b _)) (sbEq _ _)))
  | .mul a b=>sigma_ex (sigma_ex (sigma_and (sigma_and
      (sigma_term (lift2 n) (lift2 s) a _) (sigma_term (lift2 n) (lift2 s) b _)) (sbEq _ _)))

def sigma_cmp (n s:TS) (a b:NTerm) (le:Bool):Sigma (cmpD n s a b le):=
  sigma_ex (sigma_ex (sigma_and (sigma_and
    (sigma_term (lift2 n) (lift2 s) a _) (sigma_term (lift2 n) (lift2 s) b _))
    (sigma_of_bounded (match le with | true=>Bounded.le _ _ | false=>Bounded.eq _ _))))

#print axioms sigma_beta
#print axioms sigma_divBody
#print axioms sigma_len
#print axioms sigma_bit
#print axioms sigma_powGraph
#print axioms sigma_term
#print axioms sigma_cmp
end ATG.PAResearch.L2621
