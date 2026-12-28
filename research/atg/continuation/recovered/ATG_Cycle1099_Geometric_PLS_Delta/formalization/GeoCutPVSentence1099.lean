import GeoCutPackedBridge1099
import BinaryPVFOL
import GeoCutPVCorr1099
import GeoSISInputEncode1097

/-! Literal closed standard-true geometric local-optimum sentence and
    exact marked input reduction for arbitrary binary weighted graphs. -/
namespace ATG.GeoCutPVSentence1099
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL
open ATG.GeoCutRank1099 ATG.GeoCutPackedBridge1099 ATG.GeoCutPVVerify1099 ATG.GeoCutPVIncident1099
open ATG.GeoSISPack1095 ATG.GeoSISWord1095 ATG.GeoSISVerifier1096 ATG.GeoSISMarkedTotal1096
open ATG.GeoSISInputEncode1097 ATG.GeoSISPVArithmetic1096
noncomputable section
set_option maxHeartbeats 3000000

def cutStatement : Form 0:=.all (.all (.all (.some
  (.and (.le (.var 0) (sh (.var 1) one))
    (.eq (.app cutVerifierCode ![.var 3,.var 2,.var 1,.var 0]) one)))))

theorem cutStatement_standard : Holds standardStructure Fin.elim0 cutStatement:=by
  intro q n a
  change Nat at q n a
  obtain ⟨w,hsize,hw⟩:=formed_standard_total q n a
  have hlen:w.size≤a.size:=by
    by_cases h:LegalCut q n a
    · have hq:0<q.size:=Nat.size_pos.mpr (Nat.pos_of_ne_zero h.1)
      have hn:n*n≤n*n*q.size:=by simpa using Nat.mul_le_mul_left (n*n) hq
      have hh:=h.2.2
      omega
    · have hzero:w=0:=(by simpa [h] using (cutVerifier_exact _ _ _ _).mp hw)
      simp [hzero]
  refine ⟨w,?_,?_⟩
  · change w≤value standardStructure (sh (.var 1) one) _
    rw [standard_value]
    change w≤2^(a.size*Nat.size 1)
    rw [Nat.size_one,Nat.mul_one]
    exact (Nat.size_le.mp hlen).le
  · change value standardStructure (.app cutVerifierCode ![.var 3,.var 2,.var 1,.var 0]) _=value standardStructure one _
    rw [standard_value,standard_value]
    change evalCode cutVerifierCode _=1
    have he:(fun j=>evalTerm (![.var 3,.var 2,.var 1,.var 0] j)
      (extend w (extend a (extend n (extend q (Fin.elim0:Env standardStructure 0))))))=![q,n,a,w]:=by
      funext j; fin_cases j <;> rfl
    rw [he]
    exact hw

/-- Marked raw graph input, with digits in the base 2^bitlen q. No circuit
    tag or source valuation, and no primality restriction on q. -/
def encodeGraph (q n:Nat)(A:Nat→Nat→Nat):Nat:=2^(n*n*bitlen q)+pack (2^bitlen q) (flatten n A)

theorem graph_digits_bound {q n:Nat}{A:Nat→Nat→Nat}(h:∀ i,i<n→∀ j,j<n→A i j<q)(hq:q≠0):
    ∀ v∈flatten n A,v<2^bitlen q:=by
  intro v hv
  obtain ⟨k,hk,rfl⟩:=List.mem_iff_getElem.mp hv
  have hk':k<n*n:=by rwa [flatten_length] at hk
  have hn:0<n:=by by_contra! he; simp [show n=0 by omega] at hk'
  unfold flatten
  rw [List.getElem_ofFn]
  exact (h _ ((Nat.div_lt_iff_lt_mul hn).2 hk') _ (Nat.mod_lt _ hn)).trans (q_lt_base _ hq)

theorem graph_body_lt {q n:Nat}{A:Nat→Nat→Nat}(h:∀ i,i<n→∀ j,j<n→A i j<q)(hq:q≠0):
    pack (2^bitlen q) (flatten n A)<2^(n*n*bitlen q):=by
  have hb:=pack_lt _ _ (graph_digits_bound h hq)
  rw [flatten_length,←Nat.pow_mul,Nat.mul_comm (bitlen q)] at hb
  exact hb

theorem graph_legal {q n:Nat}{A:Nat→Nat→Nat}(h:∀ i,i<n→∀ j,j<n→A i j<q)(hq:q≠0)(hn:0<n):
    LegalCut q n (encodeGraph q n A):=by
  have hcore:=graph_body_lt h hq
  have hlo:2^(n*n*bitlen q)≤encodeGraph q n A:=by unfold encodeGraph; omega
  have hhi:encodeGraph q n A<2^(n*n*bitlen q+1):=by unfold encodeGraph; rw [Nat.pow_succ]; omega
  have hL: (encodeGraph q n A).size≤n*n*bitlen q+1:=Nat.size_le.mpr hhi
  have hU: ¬(encodeGraph q n A).size≤n*n*bitlen q:=fun hle=>Nat.not_lt_of_ge hlo (Nat.size_le.mp hle)
  refine ⟨hq,hn,?_⟩
  rw [size_eq_bitlen q hq]
  omega

theorem graph_read {q n:Nat}{A:Nat→Nat→Nat}(h:∀ i,i<n→∀ j,j<n→A i j<q)(hq:q≠0)
    (i j:Nat)(hi:i<n)(hj:j<n):readCell q n (encodeGraph q n A) i j=A i j:=by
  let B:=2^bitlen q
  have hB:0<B:=Nat.two_pow_pos _
  have hmarker:2^(n*n*bitlen q)=B^(n*n):=by unfold B; rw [←Nat.pow_mul,Nat.mul_comm (bitlen q)]
  have hk:i*n+j<n*n:=by
    have hh:=Nat.mul_le_mul_right n (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at hh
    omega
  have hd:digits B (encodeGraph q n A) (n*n)=flatten n A:=by
    rw [encodeGraph,hmarker,Nat.add_comm,digits_high_marker _ _ _ hB,←flatten_length n A]
    exact unpack_pack B hB _ (graph_digits_bound h hq)
  unfold readCell
  change (encodeGraph q n A/2^(bitlen q*(i*n+j)))%B=A i j
  rw [Nat.pow_mul,←digits_getD B (encodeGraph q n A) (n*n) _ hk,hd]
  exact flatten_read n i j A hi hj

def weightOriginal (k:Nat)(A:Nat→Nat→Nat):CutMatrix k:=fun i j=> (A i.val j.val:Int)

theorem accepted_original_cut {q k w:Nat}{A:Nat→Nat→Nat}
    (h:∀ i,i<k+1→∀ j,j<k+1→A i j<q)(hq:q≠0)
    (ha:evalCode cutVerifierCode ![q,k+1,encodeGraph q (k+1) A,w]=1):
    ∃ s:SignWord k,s 0=1 ∧ SignLocal (weightOriginal k A) s ∧ matrix k w=Corr s:=by
  have hlegal:=graph_legal h hq (by omega)
  have hv:RankBits (k+1) w ∧ LocalBits q (k+1) (encodeGraph q (k+1) A) w:=by
    have hv:=(cutVerifier_exact _ _ _ _).mp ha
    simpa [hlegal] using hv
  obtain ⟨_,hL⟩:=(packed_iff_local _ _ _ _).mp hv
  obtain ⟨s,hs0,hs,hM⟩:=(cut_local_iff_normalized_sign _ _).mp hL
  refine ⟨s,hs0,⟨hs.1,?_⟩,hM⟩
  intro i
  have hscore (t:SignWord k):cutScore (weight q k (encodeGraph q (k+1) A)) t=cutScore (weightOriginal k A) t:=by
    unfold cutScore
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    by_cases hjl:j<l∧t j≠t l
    · simp only [hjl,if_true,weight,weightOriginal,edgeWeight,if_pos (show j.val≤l.val by exact Nat.le_of_lt hjl.1)]
      rw [graph_read h hq _ _ j.isLt l.isLt]
    · simp [hjl]
  rw [←hscore,←hscore]
  exact hs.2 i

#print axioms cutStatement_standard
#print axioms accepted_original_cut
end
end ATG.GeoCutPVSentence1099
