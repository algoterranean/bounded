import GeoCutPVCost1099
import GeoCutPackedBridge1099
import GeoLOCBoundedMin1098

/-! Exact finite cost/flip bridge, plus a literal attained-minimum
    interface for the actual geometric verifier and formed witness map.
    The finite identities do not assert derivability in the internal PV
    calculus; arbitrary-model transfer has its explicit premises. -/
namespace ATG.GeoCutPVMinBridge1099
open scoped BigOperators
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCut
open ATG.GeoSISLift1095 ATG.GeoCutPVIncident1099 ATG.GeoCutPVVerify1099
open ATG.GeoCutPVCorr1099 ATG.GeoCutPVCost1099 ATG.GeoCutRank1099 ATG.GeoCutPackedBridge1099
noncomputable section
set_option maxHeartbeats 4000000

theorem sumN_append (a b:Nat)(f:Nat→Nat):sumN (a+b) f=sumN a f+sumN b (fun j=>f (a+j)):=by
  induction b with
  | zero=>simp [sumN]
  | succ b ih=>rw [Nat.add_succ,sumN,ih,sumN,Nat.add_assoc]

theorem sumN_rectangle (n m:Nat)(f:Nat→Nat):sumN (n*m) f=sumN n (fun i=>sumN m (fun j=>f (i*m+j))):=by
  induction n with
  | zero=>simp [sumN]
  | succ n ih=>rw [Nat.succ_mul,sumN_append,ih,sumN]

def signs (k s:Nat):SignWord k:=fun i=>bitSign (signBit s i.val)

theorem signs_ok (k s:Nat):SignWordOK (signs k s):=fun i=>bitSign_ok _

theorem corrCode_matrix (k a s:Nat)(ha:(k+1)*(k+1)≤a.size):
    matrix k (evalCode corrCode ![k+1,a,s])=Corr (signs k s):=by
  funext i j
  unfold matrix signs Corr
  rw [corrCode_bit _ _ _ _ _ ha i.isLt j.isLt,bitSign_add (by unfold signBit;omega) (by unfold signBit;omega)]

theorem flipCode_signs (k a s:Nat)(ha:k+1≤a.size)(i:Vertex k):
    signs k (evalCode flipCode (push a ![i.val,s]))=FlipSign i (signs k s):=by
  funext j
  unfold signs FlipSign
  rw [flipCode_bit _ _ _ _ (by have :=j.isLt;omega)]
  have he:j.val=i.val↔i=j:=by constructor; intro h; exact (Fin.ext h).symm; intro h; exact congrArg Fin.val h.symm
  by_cases h:i=j
  · subst j
    simp only [if_pos rfl,diagFlip]
    have hb:signBit s i.val≤1:=by unfold signBit;omega
    rcases (show signBit s i.val=0∨signBit s i.val=1 by omega) with hv|hv <;> simp [hv,bitSign]
  · simp [he,h,diagFlip]

def capacity (q k a:Nat):Int:=∑ i:Vertex k,∑ j:Vertex k,if i<j then weight q k a i j else 0

theorem costVal_cast (q k a s:Nat): (costVal q (k+1) a s:Int)+cutScore (weight q k a) (signs k s)=capacity q k a:=by
  unfold costVal
  rw [sumN_rectangle (k+1) (k+1),sumN_cast]
  unfold cutScore capacity
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [sumN_cast,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hn:0<k+1:=by omega
  have hdiv:(i.val*(k+1)+j.val)/(k+1)=i.val:=by
    rw [Nat.mul_comm i.val (k+1),Nat.mul_add_div hn,Nat.div_eq_of_lt j.isLt,add_zero]
  have hmod:(i.val*(k+1)+j.val)%(k+1)=j.val:=by
    rw [Nat.mul_comm i.val (k+1),Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  unfold costEntry
  dsimp only
  rw [hdiv,hmod]
  have he:signs k s i=signs k s j↔signBit s i.val=signBit s j.val:=by
    constructor
    · intro e; exact bitSign_inj (by unfold signBit;omega) (by unfold signBit;omega) e
    · intro e; exact congrArg bitSign e
  have hlt:i.val<j.val↔i<j:=Iff.rfl
  by_cases h:i<j
  · by_cases heq:signs k s i=signs k s j
    · have hb:=he.mp heq; simp [hlt,h,heq,hb,weight]
    · have hb:¬signBit s i.val=signBit s j.val:=fun e=>heq (he.mpr e)
      simp [hlt,h,heq,hb,weight]
  · simp [hlt,h] 

theorem costCode_complement (q k a s:Nat)(h:LegalCut q (k+1) a):
    (evalCode costCode ![q,k+1,a,s]:Int)+cutScore (weight q k a) (signs k s)=capacity q k a:=by
  rw [costCode_exact _ _ _ _ h]
  exact costVal_cast _ _ _ _

/-- Exact arbitrary sign-word cost comparison: testing formed flips is
    equivalent to verifying the untagged geometric local optimum. -/
theorem cost_min_iff_local (q k a s:Nat)(h:LegalCut q (k+1) a):
    (∀ i:Vertex k,evalCode costCode ![q,k+1,a,s]≤
      evalCode costCode ![q,k+1,a,evalCode flipCode (push a ![i.val,s])])↔
    LocalBits q (k+1) a (evalCode corrCode ![k+1,a,s]):=by
  have ha:=legal_square_clock h
  have hRank:=corrCode_rank (k+1) a s ha
  have h1:=costCode_complement q k a s h
  have h2 (i:Vertex k): (evalCode costCode ![q,k+1,a,evalCode flipCode (push a ![i.val,s])]:Int)+
      cutScore (weight q k a) (FlipSign i (signs k s))=capacity q k a:=by
    rw [←flipCode_signs k a s (legal_clock h) i]
    exact costCode_complement _ _ _ _ h
  have hiff:LocalBits q (k+1) a (evalCode corrCode ![k+1,a,s]) ↔ SignLocal (weight q k a) (signs k s):=by
    constructor
    · intro hL
      have hv:=((packed_iff_local _ _ _ _).mp ⟨hRank,hL⟩).2
      rw [corrCode_matrix _ _ _ ha] at hv
      exact (local_corr_iff _ _ (signs_ok _ _)).mp hv
    · intro hL
      have hv:CutLocal (weight q k a) (matrix k (evalCode corrCode ![k+1,a,s])):=by
        rw [corrCode_matrix _ _ _ ha]; exact (local_corr_iff _ _ (signs_ok _ _)).mpr hL
      exact ((packed_iff_local _ _ _ _).mpr ⟨hRank.1,hv⟩).2
  rw [hiff]
  constructor
  · intro hm; refine ⟨signs_ok _ _,?_⟩
    intro i; have he:=h2 i; have hh:=hm i; omega
  · intro hm i; have he:=h2 i; have hh:=hm.2 i; omega

theorem formed_cost_min_accept (q n a s:Nat)(h:LegalCut q n a)
    (hm:∀ i,i<n→evalCode costCode ![q,n,a,s]≤evalCode costCode ![q,n,a,evalCode flipCode (push a ![i,s])]):
    evalCode cutVerifierCode ![q,n,a,evalCode corrCode ![n,a,s]]=1:=by
  obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h.2.1)
  have hl:LocalBits q (k+1) a (evalCode corrCode ![k+1,a,s]):=(cost_min_iff_local _ _ _ _ h).mp (fun i=>hm i.val i.isLt)
  exact (cutVerifier_exact _ _ _ _).mpr (by simpa [h] using And.intro (corrCode_rank _ _ _ (legal_square_clock h)) hl)

#print axioms formed_cost_min_accept
end
end ATG.GeoCutPVMinBridge1099
