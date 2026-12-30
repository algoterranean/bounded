import Schedule2465
namespace ATG.PaperII.BatchState2465
open BatchPhysical2451 (schedule pairWord statePayload Pair)
open BatchPhysical2459 (Suffix)
open BatchRuntime2443 (sourceSeed)
open BatchModel (Raw)
open FiniteFairIndices (square_length square_mem)
set_option maxHeartbeats 600000

theorem suffix_bound {m:Nat}{ps:List Pair}(h:Suffix m ps):
    ps.length≤m*m ∧ ∀ p∈ps,p.1<m ∧ p.2<m:=by
  obtain ⟨pre,he⟩:=h
  have hl:=congrArg List.length he
  simp [schedule,square_length] at hl
  refine ⟨by omega,?_⟩
  intro p hp
  have hm:p∈schedule m:=by rw [he]; exact List.mem_append_right _ hp
  exact (square_mem m p.1 p.2).mp hm

theorem seed_length (m:Nat):(sourceSeed m).length=m+1:=by simp [sourceSeed,PaperI.Native.mark]

theorem pair_length (p:Pair):(pairWord p).length=2*(p.1+p.2)+9:=by
  simp [pairWord,ConePack.encode_exact,seed_length]
  omega

theorem sum_payload_bound (m:Nat)(ps:List Pair)
    (h:∀ p∈ps,p.1<m ∧ p.2<m):
    (ps.map (fun p=>(pairWord p).length)).sum≤(4*m+9)*ps.length:=by
  induction ps with
  | nil=>simp
  | cons p ps ih=>
    have hp:=h p (by simp)
    have htail:=ih (fun q hq=>h q (by simp [hq]))
    have hp':(pairWord p).length≤4*m+9:=by rw [pair_length];omega
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem state_payload_length (m:Nat)(F:Raw)(ps:List Pair):
    (statePayload m F ps).length =
      2*m+2*F.length+4*(ps.map (fun p=>(pairWord p).length)).sum+4*ps.length+11:=by
  unfold statePayload
  rw [ConePack.encode_exact]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil,seed_length]
  rw [ConePack.encode_exact]
  simp only [List.map_map,Function.comp_def,List.length_map]
  omega

theorem state_payload_bound (m:Nat)(F:Raw)(ps:List Pair)(h:Suffix m ps):
    (statePayload m F ps).length ≤ 2*m+2*F.length+4*(4*m+9)*(m*m)+4*(m*m)+11:=by
  obtain ⟨hl,hm⟩:=suffix_bound h
  have hs:=sum_payload_bound m ps hm
  have h1:=Nat.mul_le_mul_left (4*m+9) hl
  rw [state_payload_length,Nat.mul_assoc]
  omega

theorem state_payload_cubic (m:Nat)(F:Raw)(ps:List Pair)(h:Suffix m ps):
    (statePayload m F ps).length ≤ 64*(m+F.length+2)^3:=by
  have hb:=state_payload_bound m F ps h
  have hm:m≤m+F.length+2:=by omega
  have hf:F.length≤m+F.length+2:=by omega
  let N:=m+F.length+2
  have hn:2≤N:=by omega
  have h2:m*m≤N*N:=Nat.mul_le_mul hm hm
  have h3:4*m+9≤(9:Nat)*N:=by omega
  have h4:4*(4*m+9)*(m*m)≤4*(9*N)*(N*N):=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2
  have h5:4*(9*N)*(N*N)=36*N^3:=by ring
  rw [h5] at h4
  change _≤64*N^3
  have h6:N≤N^3:=by
    have h:=Nat.pow_le_pow_right (by omega : 0<N) (by decide : 1≤3)
    simpa using h
  have h7:N*N≤N^3:=by
    have h:=Nat.pow_le_pow_right (by omega : 0<N) (by decide : 2≤3)
    simpa [pow_two] using h
  omega

#print axioms suffix_bound
#print axioms state_payload_length
#print axioms state_payload_bound
#print axioms state_payload_cubic
end ATG.PaperII.BatchState2465
