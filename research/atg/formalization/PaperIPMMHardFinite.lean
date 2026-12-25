import PaperIPMMPortfolioScale
import PaperIHardAdvicePortfolioBounds
import PaperIHardConcreteSeed

namespace PaperI.PMM
open PaperI.HardNative ATG.GuardedGateCompiler ATG.GuardedAdvicePrograms ATG.GuardedAdviceAppointment
open ATG.GuardedAdviceEncoding ATG.GuardedAdviceEnumerate ATG.CoordinateResourcePrograms
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

/-- A single fixed polynomial host, independent of the number of
programs being avoided; arbitrary finite supports fit eventually. -/
theorem hardFinite_of_subpower (H : Nat→Nat)
    (hH:∀ C,SmallAtScale (fun t=>H (2^(C*t)))) :
    ∃ C : Nat,0<C ∧ HardFinite H (fun x=>2^(C*x.t)) := by
  obtain ⟨a,ha⟩:=joinedLength_exp
  let C:=a+2
  refine ⟨C,by dsimp [C];omega,?_⟩
  intro c
  let P : Fin c→AProgram:=fun i=>codeAt i.val
  let K:Nat:=Finset.univ.sup (fun i:Fin c=>support (P i))
  have hk (i:Fin c):support (P i)≤K:=Finset.le_sup (f:=fun j:Fin c=>support (P j)) (Finset.mem_univ i)
  obtain ⟨b,V,hV⟩:=portfolio_scale a ha c K
  obtain ⟨d,e,he,hB⟩:=advicePortfolio_uniform_bounds H P b
  obtain ⟨q,W,hq,hW⟩:=eventual_native_gate_obstruction (fun t=>H (2^(C*t))) (hH C) d e
  let v:=max W (max V (c+3))
  let t:=q*v
  have hv:W≤v:=le_max_left _ _
  have hvt:v≤t:=by simpa [t] using Nat.mul_le_mul_right v hq
  have htV:V≤t:=(le_max_left V (c+3)).trans ((le_max_right W _).trans hvt)
  have htc:c+3≤t:=(le_max_right V (c+3)).trans ((le_max_right W _).trans hvt)
  have ht3:3≤t:=by omega
  obtain ⟨hp,hcount,hhost⟩:=hV t htV
  let n:=2^(C*t)
  let r:=joinedLength t
  let m:=portfolioCount c K r
  let ix : Fin m→Fin c:=fun i=>((pairIndex c (choiceCount K r)).symm i).1
  let A:=portfolioAdvice c K r
  let f : Fin (widthN t)→MG:=fun j=>advicePortfolio (staticLayout t) H n r K (portfolioCode P K r) A j.val
  have hN:(staticLayout t).N≤2^t:=le_rfl
  have hK:(staticLayout t).k≤2^t:=by change t/2≤2^t;have:=exp_room t ht3;omega
  have hf (j:Fin (widthN t)):=hB t (by omega) n r K m (staticLayout t) ix A hhost hcount hN hK j.val
  have hn : ¬∀ G : Graph (widthN t) (heightK t),∀ j,
      holds 1 (EdgeInput (widthN t) (graphNext G)) (f j)↔Endpoint G ⟨0,Nat.pow_pos (by decide)⟩ j :=
    hW v hv (2^(e*t)) (Nat.pow_pos (by decide)) le_rfl f
      (fun j=>(hf j).1) (fun j=>(hf j).2.1) (fun j=>(hf j).2.2.2) (fun j=>(hf j).2.2.1)
  obtain ⟨G,hG⟩:=finite_avoid_at P K t ht3 hk H n hp hn
  let x : HardPoint:=⟨t,graphNext G,ht3,fun j hj v hv=>graphNext_bound G j v hj hv⟩
  refine ⟨x,by dsimp [x];omega,?_⟩
  intro A hA j hj
  have hlen:=joined_length_uniform t ht3 G
  have hA' : ∀ i,A i≤T (joinedLength t):=by
    intro i
    rw [←hlen]
    exact hA i
  exact hG ⟨j,hj⟩ A hA'

#print axioms hardFinite_of_subpower
end
end PaperI.PMM
