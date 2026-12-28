import GeoCutPVVerify1099
import GeoCutRank1099
import GeoSISMarkedTotal1096
import Mathlib.Data.Nat.Size

namespace ATG.GeoCutPackedBridge1099
open scoped BigOperators
open ATG.GeoCutRank1099
open ATG.GeoCutPVVerify1099
open ATG.GeoCutPVIncident1099 (cutBit cutBit_bound edgeWeight incidentEntry)
open ATG.GeoSISPack1095
open ATG.GeoSISWord1095
open ATG.BinaryPVCut (msp)
open ATG.GeoSISLift1095 (sumN)
set_option maxHeartbeats 4000000

def bitSign (b:Nat):Int:=if b=0 then 1 else -1

theorem bitSign_ok (b:Nat):IsSign (bitSign b):=by
  unfold bitSign IsSign
  split <;> simp

theorem bitSign_inj {a b:Nat}(ha:a≤1)(hb:b≤1)(h:bitSign a=bitSign b):a=b:=by
  rcases (show a=0∨a=1 by omega) with rfl|rfl <;>
    rcases (show b=0∨b=1 by omega) with rfl|rfl <;> norm_num [bitSign] at *

theorem bitSign_add {a b:Nat}(ha:a≤1)(hb:b≤1):bitSign ((a+b)%2)=bitSign a*bitSign b:=by
  rcases (show a=0∨a=1 by omega) with rfl|rfl <;>
    rcases (show b=0∨b=1 by omega) with rfl|rfl <;> norm_num [bitSign]

def matrix (k w:Nat):CutMatrix k:=fun i j=>bitSign (cutBit (k+1) w i.val j.val)

theorem rank_iff (k w:Nat):RankBits (k+1) w ↔ w.size≤(k+1)*(k+1) ∧ CutVariety (matrix k w):=by
  constructor
  · rintro ⟨hb,h⟩
    refine ⟨hb,?_⟩
    let s:SignWord k:=fun i=>matrix k w 0 i
    have he:matrix k w=Corr s:=by
      funext i j
      change bitSign (cutBit (k+1) w i.val j.val)=bitSign (cutBit (k+1) w 0 i.val)*bitSign (cutBit (k+1) w 0 j.val)
      rw [h i.val i.isLt j.val j.isLt,bitSign_add (cutBit_bound _ _ _ _) (cutBit_bound _ _ _ _)]
    rw [he]
    exact corr_variety s (fun i=>bitSign_ok _)
  · rintro ⟨hb,h⟩
    refine ⟨hb,?_⟩
    intro i hi j hj
    let I:Vertex k:=⟨i,hi⟩
    let J:Vertex k:=⟨j,hj⟩
    have he:=h.2.2.2 I 0 J 0
    rw [h.2.2.1 0,mul_one,h.2.1 I 0] at he
    apply bitSign_inj (cutBit_bound _ _ _ _) (by omega)
    rw [bitSign_add (cutBit_bound _ _ _ _) (cutBit_bound _ _ _ _)]
    exact he

def weight (q k a:Nat):CutMatrix k:=fun i j=>(edgeWeight q (k+1) a i.val j.val:Int)

theorem sumN_cast (n:Nat)(f:Nat→Nat):
    (sumN n f:Int)=∑ j:Fin n,(f j.val:Int):=by
  induction n with
  | zero=>simp [sumN]
  | succ n ih=>rw [sumN,Nat.cast_add,ih,Fin.sum_univ_castSucc]; rfl

theorem one_incident (q k a w:Nat)(i j:Vertex k):
    (incidentEntry q (k+1) a w i.val 0 j.val:Int)-
      (incidentEntry q (k+1) a w i.val 1 j.val:Int)=
        if i=j then 0 else weight q k a i j*matrix k w i j:=by
  have h:=cutBit_bound (k+1) w i.val j.val
  have he:i.val=j.val↔i=j:=Fin.ext_iff.symm
  rcases (show cutBit (k+1) w i.val j.val=0∨cutBit (k+1) w i.val j.val=1 by omega) with hb|hb <;>
    by_cases hij:i=j <;> simp [incidentEntry,weight,matrix,bitSign,hb,hij,he]

theorem incident_as_row (q k a w:Nat)(h:CutVariety (matrix k w))(i:Vertex k):
    GeoCutRank1099.incidentSum (weight q k a) (matrix k w) i =
      ∑ j:Vertex k,if i=j then 0 else weight q k a i j*matrix k w i j:=by
  classical
  unfold GeoCutRank1099.incidentSum
  have hs (j l:Vertex k):weight q k a j l=weight q k a l j:=by
    unfold weight edgeWeight
    rcases lt_trichotomy j l with hj|he|hl
    · simp [show j.val≤l.val from le_of_lt hj,show ¬l.val≤j.val from not_le_of_gt hj]
    · subst l; rfl
    · simp [show ¬j.val≤l.val from not_le_of_gt hl,show l.val≤j.val from le_of_lt hl]
  have ht (j l:Vertex k):
      (if j<l ∧ (i=j∨i=l) then weight q k a j l*matrix k w j l else 0)=
      (if j=i ∧ i < l then weight q k a i l*matrix k w i l else 0)+
      (if l=i ∧ j < i then weight q k a i j*matrix k w i j else 0):=by
    by_cases hj:j=i <;> by_cases hl:l=i <;> subst_vars <;>
      simp_all [hs,h.2.1,eq_comm]
  simp_rw [ht,Finset.sum_add_distrib]
  have hfirst :
      (∑ j:Vertex k,∑ l:Vertex k,if j=i ∧ i < l then weight q k a i l*matrix k w i l else 0)=
        ∑ l:Vertex k,if i < l then weight q k a i l*matrix k w i l else 0:=by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl:i<l <;> simp [hl]
  have hsecond :
      (∑ j:Vertex k,∑ l:Vertex k,if l=i ∧ j < i then weight q k a i j*matrix k w i j else 0)=
        ∑ j:Vertex k,if j < i then weight q k a i j*matrix k w i j else 0:=by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj:j < i <;> simp [hj]
  rw [hfirst,hsecond,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with hlt|he|hgt
  · simp [hlt,ne_of_lt hlt,not_lt_of_ge (le_of_lt hlt)]
  · subst j; simp
  · simp [hgt,ne_of_gt hgt,not_lt_of_ge (le_of_lt hgt)]

theorem incident_iff (q k a w:Nat)(h:CutVariety (matrix k w))(i:Vertex k):
    GeoCutPVIncident1099.incidentSum q (k+1) a w i.val 0≤GeoCutPVIncident1099.incidentSum q (k+1) a w i.val 1 ↔
      GeoCutRank1099.incidentSum (weight q k a) (matrix k w) i≤0:=by
  have he: (GeoCutPVIncident1099.incidentSum q (k+1) a w i.val 0:Int)-
      (GeoCutPVIncident1099.incidentSum q (k+1) a w i.val 1:Int)=
        GeoCutRank1099.incidentSum (weight q k a) (matrix k w) i:=by
    unfold GeoCutPVIncident1099.incidentSum
    rw [sumN_cast,sumN_cast,←Finset.sum_sub_distrib,incident_as_row q k a w h i]
    exact Finset.sum_congr rfl (fun j _=>one_incident q k a w i j)
  omega

theorem packed_iff_local (q k a w:Nat):
    RankBits (k+1) w ∧ LocalBits q (k+1) a w ↔
      w.size≤(k+1)*(k+1)∧CutLocal (weight q k a) (matrix k w):=by
  rw [rank_iff,local_iff_incident]
  constructor
  · rintro ⟨⟨hb,hV⟩,hL⟩
    exact ⟨hb,hV,fun i=>(incident_iff q k a w hV i).mp (hL i.val i.isLt)⟩
  · rintro ⟨hb,hV,hL⟩
    exact ⟨⟨hb,hV⟩,fun i hi=>(incident_iff q k a w hV ⟨i,hi⟩).mpr (hL ⟨i,hi⟩)⟩

def digit {k:Nat}(X:CutMatrix k)(i j:Nat):Nat:=
  if hi:i<k+1 then if hj:j<k+1 then if X ⟨i,hi⟩ ⟨j,hj⟩=1 then 0 else 1 else 0 else 0

theorem digit_bound {k:Nat}(X:CutMatrix k)(i j:Nat):digit X i j<2:=by
  unfold digit
  split
  · split
    · split <;> decide
    · decide
  · decide

def packMatrix {k:Nat}(X:CutMatrix k):Nat:=pack 2 (flatten (k+1) (digit X))

theorem packed_size {k:Nat}(X:CutMatrix k):(packMatrix X).size≤(k+1)*(k+1):=by
  apply Nat.size_le.mpr
  unfold packMatrix
  have h:=pack_lt 2 (flatten (k+1) (digit X)) (by
    intro a ha
    obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp ha
    rw [←he]
    unfold flatten
    rw [List.getElem_ofFn]
    exact digit_bound _ _ _)
  rwa [flatten_length] at h

theorem packed_read {k:Nat}(X:CutMatrix k)(i j:Vertex k):
    cutBit (k+1) (packMatrix X) i.val j.val=digit X i.val j.val:=by
  have hb:∀ a∈flatten (k+1) (digit X),a<2:=by
    intro a ha
    obtain ⟨l,hl,he⟩:=List.mem_iff_getElem.mp ha
    rw [←he]
    unfold flatten
    rw [List.getElem_ofFn]
    exact digit_bound _ _ _
  have he:=unpack_pack 2 (by decide) (flatten (k+1) (digit X)) hb
  rw [flatten_length] at he
  unfold packMatrix cutBit msp
  rw [←ATG.GeoSISMarkedTotal1096.digits_getD _ _ _ _ (row_major_in_range _ _ _ i.isLt j.isLt),he]
  exact flatten_read _ _ _ _ i.isLt j.isLt

theorem packed_matrix_exact {k:Nat}(X:CutMatrix k)(h:CutVariety X):matrix k (packMatrix X)=X:=by
  funext i j
  unfold matrix
  rw [packed_read]
  simp only [digit,i.isLt,j.isLt,dite_true]
  rcases h.1 i j with he|he <;> simp [he,bitSign]

theorem packed_total (q k a:Nat):∃ w:Nat,RankBits (k+1) w∧LocalBits q (k+1) a w:=by
  obtain ⟨X,hX⟩:=finite_cut_local (weight q k a)
  refine ⟨packMatrix X,(packed_iff_local _ _ _ _).mpr ⟨packed_size _,?_⟩⟩
  rwa [packed_matrix_exact X hX.1]

theorem formed_standard_total (q n a:Nat):∃ w:Nat,w.size≤n*n ∧ ATG.BinaryPVFormation.evalCode cutVerifierCode ![q,n,a,w]=1:=by
  by_cases h:LegalCut q n a
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt h.2.1)
    obtain ⟨w,hR,hL⟩:=packed_total q k a
    exact ⟨w,hR.1,(cutVerifier_exact _ _ _ _).mpr (by simpa [h] using And.intro hR hL)⟩
  · exact ⟨0,by simp,(cutVerifier_exact _ _ _ _).mpr (by simp [h])⟩

#print axioms formed_standard_total
end ATG.GeoCutPackedBridge1099

