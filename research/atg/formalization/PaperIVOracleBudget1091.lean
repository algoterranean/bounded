import PaperIVProtocolField1091
import PNP.Complexity.Polynomial
namespace ATG.PaperIVOracleBudget1091
open ATG.PaperIVFullOracleProtocol1091 ATG.PaperIVSourceRequests1091 ATG.PaperIVReplyCollect1091
open ATG.PaperIVRequestSchedule1091 ATG.PaperIVUnaryParams1091 ATG.PaperIVUnaryPrime1090
open ATG.PaperIVUnaryModArith1090 ATG.PaperIVUnaryPair1090 ATG.PaperIVUnaryFieldSearch1090
open ATG.PaperIVUnaryParamChoice1090 ATG.PaperIVOddPrimeEnum1090 ATG.PaperIVPrimeSupply1079
open ATG.PaperIVCRTBitFold1089 ATG.PaperIVCRTOracleBit1089 ATG.PaperIVCoordinate1087 ATG.BinaryPVCut
open PNP.Complexity.Polynomial

theorem polyDom_pow (f : Nat→Nat) (h : PolyDom f) (k : Nat) :
    PolyDom (fun n=>f n^k) := by
  induction k with
  | zero => simpa [pow_zero] using polyDom_const 1
  | succ k ih => simpa [pow_succ] using polyDom_mul ih h

theorem addCost_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => addCost (a n)) := by
  unfold addCost
  exact (polyDom_add (polyDom_mul (polyDom_add (polyDom_mul (polyDom_const 2) ha) (polyDom_const 1)) (polyDom_add (polyDom_mul (polyDom_const 4) (polyDom_add (polyDom_mul (polyDom_const 3) ha) (polyDom_const 1))) (polyDom_const 1))) (polyDom_mul (polyDom_const 4) (polyDom_add (polyDom_mul (polyDom_const 2) ha) (polyDom_const 1))))

theorem mulCost_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => mulCost (a n)) := by
  unfold mulCost
  exact (polyDom_add (polyDom_mul (polyDom_add (polyDom_mul ha ha) (polyDom_const 1)) (polyDom_add (polyDom_mul (polyDom_const 4) (polyDom_add (polyDom_add ha (polyDom_mul ha ha)) (polyDom_const 1))) (polyDom_const 1))) (polyDom_mul (polyDom_mul (polyDom_const 4) (polyDom_add ha (polyDom_const 1))) (polyDom_add ha (polyDom_const 1))))

theorem pairCost_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => pairCost (a n)) := by
  unfold pairCost
  exact (polyDom_add (polyDom_add (polyDom_mul (polyDom_const 5) (mulCost_poly _ ha)) (polyDom_mul (polyDom_const 2) (addCost_poly _ ha))) (polyDom_const 1))

theorem baseTestCost_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => baseTestCost (a n)) := by
  unfold baseTestCost
  exact (polyDom_add (polyDom_add (polyDom_mul ha (polyDom_add (polyDom_add (mulCost_poly _ ha) (polyDom_mul (polyDom_const 4) (polyDom_add ha (polyDom_const 1)))) (polyDom_const 1))) (polyDom_const 2)) (polyDom_mul (polyDom_const 4) (polyDom_pow _ (polyDom_add ha (polyDom_const 1)) 2)))

theorem orderCost_poly (a b : Nat→Nat) (ha : PolyDom a) (hb : PolyDom b) : PolyDom (fun n => orderCost (a n) (b n)) := by
  unfold orderCost
  exact (polyDom_add (polyDom_add (polyDom_mul (polyDom_mul (polyDom_const 2) hb) (polyDom_add (pairCost_poly _ ha) (polyDom_const 1))) (polyDom_const 2)) (polyDom_mul (polyDom_const 8) (polyDom_add (polyDom_add hb ha) (polyDom_const 1))))

theorem trialBudget_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => trialBudget (a n)) := by
  unfold trialBudget
  exact (polyDom_add (polyDom_mul (polyDom_add ha (polyDom_const 1)) (polyDom_add (polyDom_mul (polyDom_const 4) (polyDom_add (polyDom_add ha ha) (polyDom_const 1))) (polyDom_const 1))) (polyDom_const 2))

theorem enumBudget_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => enumBudget (a n)) := by
  unfold enumBudget
  exact (polyDom_add (polyDom_add (polyDom_add (polyDom_mul ha (trialBudget_poly _ ha)) (polyDom_const 1)) (polyDom_mul (polyDom_const 4) (polyDom_pow _ (polyDom_add ha (polyDom_const 1)) 2))) (polyDom_const 4))

theorem baseBudget_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => baseBudget (a n)) := by
  unfold baseBudget
  exact (polyDom_add (polyDom_add (polyDom_mul ha (polyDom_add (baseTestCost_poly _ ha) (polyDom_const 1))) (polyDom_const 1)) (polyDom_mul (polyDom_const 5) (polyDom_pow _ (polyDom_add ha (polyDom_const 1)) 3)))

theorem exponentBudget_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => exponentBudget (a n)) := by
  unfold exponentBudget
  exact (polyDom_add (polyDom_add (polyDom_mul (polyDom_add (polyDom_pow _ ha 2) (polyDom_const 1)) (polyDom_add (polyDom_mul (polyDom_const 8) (polyDom_add (polyDom_pow _ ha 2) (polyDom_const 1))) (polyDom_const 1))) (polyDom_mul (polyDom_const 4) (polyDom_pow _ (polyDom_add ha (polyDom_const 1)) 2))) (polyDom_const 1))

theorem pairBudget_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => pairBudget (a n)) := by
  unfold pairBudget
  exact (polyDom_add (polyDom_add (polyDom_mul (polyDom_mul ha ha) (polyDom_add (orderCost_poly _ _ ha (polyDom_pow _ ha 2)) (polyDom_const 1))) (polyDom_const 1)) (polyDom_mul (polyDom_const 14) (polyDom_pow _ (polyDom_add ha (polyDom_const 1)) 3)))

theorem paramBudget_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => paramBudget (a n)) := by
  unfold paramBudget
  exact (polyDom_add (polyDom_add (polyDom_add (polyDom_add (baseBudget_poly _ ha) (exponentBudget_poly _ ha)) (pairBudget_poly _ ha)) (polyDom_mul (polyDom_const 4) (polyDom_add ha (polyDom_const 1)))) (polyDom_const 1))

theorem requestBudget_poly (a b : Nat→Nat) (ha : PolyDom a) (hb : PolyDom b) : PolyDom (fun n => requestBudget (a n) (b n)) := by
  unfold requestBudget
  exact (polyDom_add (polyDom_add (paramBudget_poly _ ha) (polyDom_mul (polyDom_const 4) (polyDom_add (polyDom_add (polyDom_mul (polyDom_const 4) (polyDom_add ha (polyDom_const 1))) hb) (polyDom_const 1)))) (polyDom_const 1))

theorem stageBudget_poly (a b : Nat→Nat) (ha : PolyDom a) (hb : PolyDom b) : PolyDom (fun n => stageBudget (a n) (b n)) := by
  unfold stageBudget
  exact (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_mul ha (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_mul (polyDom_add (polyDom_mul (polyDom_const 12) ha) (polyDom_const 5)) hb) (polyDom_const 1)) (polyDom_mul (polyDom_const 2) (polyDom_add (polyDom_add ha ha) (polyDom_const 1)))) (polyDom_mul (polyDom_const 2) (polyDom_add hb (polyDom_const 1)))) (polyDom_const 1))) (polyDom_mul (polyDom_add (polyDom_mul (polyDom_const 2) (polyDom_add hb (polyDom_const 1))) (polyDom_const 1)) ha)) (polyDom_const 1)) (polyDom_mul (polyDom_const 2) hb)) (polyDom_const 2))

theorem primeBound_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => primeBound (a n)) := by
  unfold primeBound
  exact (polyDom_mul (polyDom_const 64) (polyDom_pow _ (polyDom_add ha (polyDom_const 2)) 2))

theorem boundCost_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => boundCost (a n)) := by
  unfold boundCost
  exact (polyDom_mul (polyDom_const 1024) (polyDom_pow _ (polyDom_add ha (polyDom_const 3)) 2))

theorem crtWidth_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => crtWidth (a n)) := by
  unfold crtWidth
  exact (polyDom_add (polyDom_mul ha (polyDom_add ha (polyDom_const 1))) (polyDom_const 1))

theorem protocolBudget_poly (a : Nat→Nat) (ha : PolyDom a) : PolyDom (fun n => protocolBudget (a n)) := by
  unfold protocolBudget
  exact (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_mul (polyDom_const 68) (polyDom_pow _ (polyDom_add ha (polyDom_const 1)) 2)) (polyDom_mul (polyDom_const 600) (polyDom_pow _ (polyDom_add ha (polyDom_const 1)) 4))) (boundCost_poly _ ha)) (polyDom_add (polyDom_mul (primeBound_poly _ ha) (enumBudget_poly _ (primeBound_poly _ ha))) (polyDom_const 1))) (polyDom_mul (polyDom_add (primeBound_poly _ ha) (polyDom_const 1)) (requestBudget_poly _ _ (primeBound_poly _ ha) (polyDom_add (polyDom_add (polyDom_mul (polyDom_const 8) (polyDom_pow _ ha 2)) (polyDom_mul (polyDom_const 16) ha)) (polyDom_const 6))))) (polyDom_const 1)) (polyDom_const 1))

theorem fullBudget_poly : PolyDom fullBudget := by
  unfold fullBudget
  exact (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_add (protocolBudget_poly _ polyDom_id) (polyDom_mul (polyDom_mul (polyDom_add (primeBound_poly _ polyDom_id) (polyDom_const 1)) (polyDom_const 4)) (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_add (polyDom_mul (polyDom_const 4) (polyDom_add (primeBound_poly _ polyDom_id) (polyDom_const 1))) (polyDom_mul (polyDom_const 8) (polyDom_pow _ polyDom_id 2))) (polyDom_mul (polyDom_const 16) polyDom_id)) (polyDom_const 6)) (primeBound_poly _ polyDom_id)) (primeBound_poly _ polyDom_id)) (polyDom_const 1)))) (polyDom_const 1)) (polyDom_mul (polyDom_add (primeBound_poly _ polyDom_id) (polyDom_const 1)) (stageBudget_poly _ _ (primeBound_poly _ polyDom_id) (crtWidth_poly _ (primeBound_poly _ polyDom_id))))) (polyDom_mul (polyDom_const 2) (crtWidth_poly _ (primeBound_poly _ polyDom_id)))) (polyDom_const 2))

theorem fullProtocol_polynomial :
    ∃ p : PNP.Complexity.Polynomial, ∀ xs O,
      (∀ s∈(sourceRequests xs).requests,answerOK O s) →
        decodeBits (fullProtocol xs O).answer=sourceCount xs ∧
        (fullProtocol xs O).ticks≤eval p xs.length := by
  obtain ⟨p,hp⟩ := fullBudget_poly
  refine ⟨p,?_⟩
  intro xs O h
  obtain ⟨he,ht⟩ := fullProtocol_correct xs O h
  exact ⟨he,ht.trans (hp xs.length)⟩

#print axioms polyDom_pow
#print axioms fullBudget_poly
#print axioms fullProtocol_polynomial
end ATG.PaperIVOracleBudget1091
