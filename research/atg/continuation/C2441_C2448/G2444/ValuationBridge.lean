import ValuationAddresses
namespace G2444
open G2436 ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut
open PNP.TM PNP.Strings PNP.Complexity
noncomputable section

/-- Extensional bridge to any exact local-tableau run assignment. It checks
the real formed lift's prefix, all row addresses, and actual total width.
L's extendRun has precisely these three fields; proving its local rule
recurrence against physical step identifies the whole valuation. -/
theorem valuation_bridge {n k} (tm : TM k) (width time : Polynomial)
 (x : Args n) (w : Nat)
 (d T B F L : Nat)
 (hd:d=width.eval (rawTuple x).length)
 (raw : BitString) (hraw:raw=encodeSD (rawTuple x) (paddedBits d w))
 (hT:T=time.eval raw.length)
 (hB:B=raw.length+T+1) (hF:F=rowWidth k B) (hL:L=d+1+(T+1)*F)
 (A : Nat→Bool)
 (chart : A 0=true)
 (input : ∀ j<d,A (j+1)=(paddedBits d w)[j]?.getD false)
 (row : ∀ t≤T,∀ j<F,A (d+1+t*F+j)=true↔rowTruth B (steps tm (initConfig tm raw) t) j) :
 valuationWord tm width time x w = List.ofFn (fun i : Fin L=>A i.val) := by
 subst d raw T B F L
 let d:=width.eval (rawTuple x).length
 let raw:=encodeSD (rawTuple x) (paddedBits d w)
 let T:=time.eval raw.length
 let B:=raw.length+T+1
 let F:=rowWidth k B
 let L:=d+1+(T+1)*F
 have hwidth:(valuationWord tm width time x w).length=L:=valuationWord_length tm width time x w
 apply List.ext_getElem
 · rw [List.length_ofFn]
   exact hwidth
 · intro i h1 h2
   have hi:i<L:=by rwa [hwidth] at h1
   rw [List.getElem_ofFn]
   change (valuationWord tm width time x w)[i]=A i
   have ex : (valuationWord tm width time x w)[i]?.getD false=true↔A i=true := by
     by_cases h0:i=0
     · rw [h0,valuation_chart,chart]
     · by_cases h:i<d+1
       · have hidx:i-1<d:=by omega
         have he:i-1+1=i:=by omega
         have hh:=valuation_input tm width time x w (i-1) hidx
         rw [he] at hh
         have ha:=input (i-1) hidx
         rw [he] at ha
         rw [ha]
         exact hh
       · let t:=(i-(d+1))/F
         let j:=(i-(d+1))%F
         have hf:0<F:=by simp [F,rowWidth]
         have hj:j<F:=Nat.mod_lt _ hf
         have ht:t≤T:=by
           apply Nat.lt_succ_iff.mp
           apply (Nat.div_lt_iff_lt_mul hf).mpr
           change i-(d+1)<(T+1)*F
           omega
         have he:i=d+1+t*F+j:=by
           have hqr:=Nat.mod_add_div (i-(d+1)) F
           change j+F*t=i-(d+1) at hqr
           rw [Nat.mul_comm F t] at hqr
           omega
         have hr:=valuation_row tm width time x w t j ht hj
         dsimp only at hr
         change (valuationWord tm width time x w)[d+1+t*F+j]?.getD false=true↔_ at hr
         rw [he,hr]
         exact (row t ht j hj).symm
   rw [List.getElem?_eq_getElem h1] at ex
   exact Bool.eq_iff_iff.mpr ex

#print axioms valuation_bridge
end
end G2444
