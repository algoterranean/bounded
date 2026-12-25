import PaperIIPCMTablesEncoding
/-! Literal output length of a full table of genuine fixed native search
results. The exponent is fixed from the given ordinary WRep routine;
there is no uniform claim for arbitrary variable code exponents. -/
namespace ATG.PaperII.PCMTablesBudget
open PaperI.Native PCMKernelClosure PCMClocked PCMEnum PCMSizeSynthesis
open ConePack

theorem point_length (f:Word→Word) (r:Routine)
    (hr:∀ x,searchValue r (mark x)=mark (f x)) (x:Word) :
    (f x).length+1≤(x.length+2)^r.degree := by
  have h:=searchValue_length r (mark x)
  rw [hr] at h
  simpa [clockBudget,mark] using h

theorem table_length (f:Word→Word) (r:Routine)
    (hr:∀ x,searchValue r (mark x)=mark (f x)) (x:Word) :
    (tabulate f x).length ≤ 2*((x.length+1)*(x.length+2)^r.degree)+2*(x.length+1)+1 := by
  unfold tabulate
  have h:=encodeList_uniform ((List.range (x.length+1)).map (fun i=>f (List.replicate i true)))
      ((x.length+2)^r.degree) (by
    intro w hw
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hw
    have h0:=point_length f r hr (List.replicate i true)
    have hi':i≤x.length:=by have:=List.mem_range.mp hi;omega
    have h1:(i+2)^r.degree≤(x.length+2)^r.degree:=Nat.pow_le_pow_left (by omega) _
    simp only [List.length_replicate] at h0
    omega)
  simpa using h

theorem table_power (f:Word→Word) (r:Routine)
    (hr:∀ x,searchValue r (mark x)=mark (f x)) (x:Word) :
    (tabulate f x).length ≤ (x.length+2)^(r.degree+4) := by
  let b:=x.length+2
  have hb:2≤b:=by dsimp [b];omega
  have h:=table_length f r hr x
  have hp:0<b^r.degree:=Nat.pow_pos (by omega)
  have hmul:(x.length+1)*b^r.degree≤b*b^r.degree:=Nat.mul_le_mul_right _ (by dsimp [b];omega)
  have h2:b*b^r.degree+b≤2*(b*b^r.degree):=by
    have hh:b≤b*b^r.degree:=by simpa using Nat.mul_le_mul_left b (show 1≤b^r.degree by omega)
    omega
  have h8:8*b≤b^4:=by
    have ha:8≤b^3:=(show 8≤2^3 by decide).trans (Nat.pow_le_pow_left hb 3)
    rw [show 4=3+1 by decide,Nat.pow_add,Nat.pow_one]
    exact Nat.mul_le_mul_right _ ha
  have h8':8*(b*b^r.degree)≤b^4*b^r.degree:=by
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ h8
  change (tabulate f x).length≤b^(r.degree+4)
  rw [Nat.pow_add,Nat.mul_comm (b^r.degree)]
  change (tabulate f x).length≤b^4*b^r.degree
  change (tabulate f x).length≤2*((x.length+1)*b^r.degree)+2*(x.length+1)+1 at h
  omega

#print axioms point_length
#print axioms table_length
#print axioms table_power
end ATG.PaperII.PCMTablesBudget
