import EchoLoop3539
namespace ATG.PAResearch.Z3539
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3370
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def twoHeads3539(H:A.α→A.α)(x y:A.α):A.α→A.α:=fun j=>if j=A.zero then x else if j=num M 3 then y else H j
include P in
theorem twoHeadMove3539(H:A.α→A.α)(x y x' y':A.α)(m0 m3 j:Nat)
 (h0:moveI M x x' (num M m0))(h3:moveI M y y' (num M m3)):
 moveI M (twoHeads3539 A P H x y (num M j)) (twoHeads3539 A P H x' y' (num M j)) (num M (copyMv3539 m0 m3 j)):=by
 by_cases hz:j=0
 · subst j;simpa [twoHeads3539,copyMv3539,show num M 0=A.zero from rfl] using h0
 · have hne:num M j≠A.zero:=fun h=>hz (numInj2981 A P (show num M j=num M 0 from h))
   by_cases h:j=3
   · subst j;simpa [twoHeads3539,copyMv3539,hne] using h3
   · have hne3:num M j≠num M 3:=fun he=>h (numInj2981 A P he)
     simp [twoHeads3539,copyMv3539,hz,h,hne,hne3]
     exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)

include P in
theorem copyMarker3539(raw:List Bool)(n T i W F L:A.α)(H:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hPaid:leP A (A.succ (A.succ i)) T)
 (hf:Frame3370 A P (num M 2202) (num M 12) n T i (num M eend3539) W
    (twoHeads3539 A P H (A.succ (A.succ L)) A.zero) V)
 (hRight:V A.zero (A.succ (A.succ L))=num M 2)
 (hMarker:V A.zero (A.succ L)=num M 1)(hTable:OCopyRows3539 raw):
 Frame3370 A P (num M 2202) (num M 12) n T (A.succ (A.succ i)) (num M ecopy3539) W
   (twoHeads3539 A P H L (A.succ A.zero)) V:=by
 have hi:ltP A (A.succ i) T:=(succ_le_lt A C _ _).mp hPaid
 have hi0:=lt_trans A C _ _ _ (lt_self_succ A C i) hi
 have hmL(x:A.α):moveI M (A.succ x) x (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
 have hmR(x:A.α):moveI M x (A.succ x) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
 have hmS(x:A.α):moveI M x x (num M 1):=Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
 have hf1:=copyStep3539 A P raw 2202 12 eend3539 2 eskip3539 0 0 2 false n T i W F
   (twoHeads3539 A P H (A.succ (A.succ L)) A.zero) (twoHeads3539 A P H (A.succ L) (A.succ A.zero)) V
   (by decide) (by decide) hTrace hi0 hf (by simpa [twoHeads3539,show num M 0=A.zero from rfl] using hRight) hTable.2.1
   (fun j _=>twoHeadMove3539 A P H _ _ _ _ 0 2 j (hmL _) (hmR _))
 rw [scEq3005 A P] at hf1
 have hf1':Frame3370 A P (num M 2202) (num M 12) n T (A.succ i) (num M eskip3539) W
     (twoHeads3539 A P H (A.succ L) (A.succ A.zero)) V:=by simpa [copyV3539] using hf1
 have hf2:=copyStep3539 A P raw 2202 12 eskip3539 1 ecopy3539 0 0 1 false n T (A.succ i) W F
   (twoHeads3539 A P H (A.succ L) (A.succ A.zero)) (twoHeads3539 A P H L (A.succ A.zero)) V
   (by decide) (by decide) hTrace hi hf1' (by simpa [twoHeads3539,show num M 0=A.zero from rfl] using hMarker) hTable.2.2.1
   (fun j _=>twoHeadMove3539 A P H _ _ _ _ 0 1 j (hmL _) (hmS _))
 rw [scEq3005 A P] at hf2
 simpa [copyV3539] using hf2

-- The actual marked numeric index p has its counter little-endian,
-- marker at bit L. Seek that marker and skip it rather than copying it.
include P in
theorem actualEendMarker3539(raw:List Bool)(n T start W F L p:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hInit:Frame3370 A P (num M 2202) (num M 12) n T start (num M eend3539) W H0 V)
 (hPaid:leP A (A.succ (A.succ (A.add start (A.succ L)))) T)
 (h0:H0 A.zero=A.succ A.zero)(h3:H0 (num M 3)=A.zero)
 (hCounter:∀idx,leP A idx L→V A.zero (A.succ idx)=(if (M).bit idx p then num M 1 else A.zero))
 (hMarked:(M).bit L p)(hRight:V A.zero (A.succ (A.succ L))=num M 2)(hTable:OCopyRows3539 raw):
 Frame3370 A P (num M 2202) (num M 12) n T (A.succ (A.succ (A.add start (A.succ L)))) (num M ecopy3539) W
   (twoHeads3539 A P H0 L (A.succ A.zero)) V:=by
 have hRead:∀k,ltP A k (A.succ L)→∃tr:Nat,tr<2∧V A.zero (A.add (H0 A.zero) k)=num M tr:=by
   intro k hk
   rw [h0,succ_add A C,zero_add A C,hCounter k ((lt_succ_le A C _ _).mp hk)]
   by_cases h:(M).bit k p
   · exact ⟨1,by decide,by simp [h]⟩
   · exact ⟨0,by decide,by simp [h,show num M 0=A.zero from rfl]⟩
 have hSeekEnd:leP A (A.add start (A.succ L)) T:=le_trans A C _ _ _
   (lt_le A _ _ (lt_self_succ A C _)) (lt_le A _ _ ((succ_le_lt A C _ _).mp hPaid))
 have hSeek:=eendAll3539 A P raw n T start W F (A.succ L) H0 V hTrace hInit hSeekEnd hRead hTable
 have he:echoH3539 A H0 (A.succ L)=twoHeads3539 A P H0 (A.succ (A.succ L)) A.zero:=by
   funext j
   by_cases hj:j=A.zero
   · subst j;simp [echoH3539,twoHeads3539,h0,succ_add A C,zero_add A C]
   · by_cases hk:j=num M 3
     · subst j;simp [echoH3539,twoHeads3539,hj,h3]
     · simp [echoH3539,twoHeads3539,hj,hk]
 rw [he] at hSeek
 have hm:V A.zero (A.succ L)=num M 1:=by rw [hCounter L (le_refl A C _)];simp [hMarked]
 exact copyMarker3539 A P raw n T (A.add start (A.succ L)) W F L H0 V hTrace hPaid hSeek hRight hm hTable

#print axioms twoHeadMove3539
#print axioms copyMarker3539
#print axioms actualEendMarker3539
end ATG.PAResearch.Z3539
