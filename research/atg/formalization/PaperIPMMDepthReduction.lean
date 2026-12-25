import PaperIPMMGateLayer
namespace PaperI.PMM
open ATG.GuardedGateCompiler PaperI.HardNative
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {N k B H : Nat}

/-! A schedule carries exact natural inequalities at all levels, with
the parent count multiplying by B on descending to child formulas.
No unbounded circuit-size parameter appears in the degree/rank bound. -/
inductive DepthSchedule (B H k N : Nat) : Nat→Nat→Nat→Nat→Prop where
  | zero (m : Nat) : DepthSchedule B H k N 0 m N 1
  | step {d m n l r s : Nat}:
      DepthSchedule B H k N d (m*B) n r →
      0<l→s≤l→l≤n→2*(r*s)*(r*s)≤l→
      n*m*scaleNumerator k (H+1) l r s<(n+1-s)^s→
      DepthSchedule B H k N (d+1) m l (r*(4*r*s))

/-- The shrinking graph family is physically embedded by fixed matching
completions. The distinguished source and all surviving output labels
transport exact endpoint predicates through every step. -/
structure Slice (N n k : Nat) (root : Fin N) where
  liftGraph : Graph n k→Graph N k
  source : Fin n
  target : Fin n↪Fin N
  endpoint : ∀ G b,Endpoint (liftGraph G) root (target b)↔Endpoint G source b

def initialSlice (root : Fin N) : Slice N N k root := ⟨id,root,Function.Embedding.refl _,fun _ _=>Iff.rfl⟩

def refineSlice {n l : Nat} {root : Fin N} (S : Slice N n k root) (R : Restriction n k l)
    (hr:S.source∈R.live 0) : Slice N l k root where
  liftGraph G:=S.liftGraph ((completionGraphEquiv R).symm G).val
  source:=(freeName R 0).symm ⟨S.source,hr⟩
  target:=⟨fun b=>S.target (freeName R (Fin.last k) b).val,fun a b h=>(freeName R (Fin.last k)).injective (Subtype.ext (S.target.injective h))⟩
  endpoint G b:=by
    change Endpoint (S.liftGraph ((completionGraphEquiv R).symm G).val) root (S.target (freeName R (Fin.last k) b).val) ↔ Endpoint G ((freeName R 0).symm ⟨S.source,hr⟩) b
    rw [S.endpoint]
    let G' : Completion R:=(completionGraphEquiv R).symm G
    have h:=residual_endpoint R G' ((freeName R 0).symm ⟨S.source,hr⟩) b
    rw [Equiv.apply_symm_apply] at h
    have hg:residualGraph R G'=G:=(completionGraphEquiv R).apply_symm_apply G
    rw [hg] at h
    exact h

def pairIndex (m B : Nat) : (Fin m × Fin B)≃Fin (m*B) :=
  Fintype.equivOfCardEq (by simp)

theorem gate_depth_reduction (p : Nat) (I : Graph N k→Nat→Nat→Prop)
    (hI:∀ j v,∃ T : QueryTree N k,HeightLE 1 T ∧ ∀ G,evaluate G T=true↔I G j v)
    (root : Fin N) (hb:1≤B) {d m n r : Nat} (schedule:DepthSchedule B H k N d m n r) :
    ∀ f : Fin m→MG,(∀ j,depthBound d (f j))→(∀ j,fanBound B (f j))→
      (∀ j,smallBound H (f j))→(∀ j,noMod (f j))→
      ∃ S : Slice N n k root,∃ U : Fin m→QueryTree n k,(∀ j,HeightLE r (U j))∧
        ∀ G j,evaluate G (U j)=true↔holds p (I (S.liftGraph G)) (f j) := by
  induction schedule with
  | zero m=>
    intro f hd hf hh hm
    have he (j:Fin m):∃ T : QueryTree N k,HeightLE 1 T ∧ ∀ G,evaluate G T=true↔holds p (I G) (f j) := by
      have h:=hd j
      cases hg:f j with
      | const b=>exact ⟨.leaf b,trivial,fun _=>Iff.rfl⟩
      | read a v=>
        obtain ⟨T,hT,hcorr⟩:=hI a v
        exact ⟨T,hT,hcorr⟩
      | neg a | all _ _ | any _ _ | mod _ _ _ | table _ _ _=>rw [hg] at h;exact h.elim
    refine ⟨initialSlice root,fun j=>(he j).choose,fun j=>(he j).choose_spec.1,?_⟩
    intro G j
    exact (he j).choose_spec.2 G
  | @step d m n l r s sc hl hs hn hroom hscale ih=>
    intro f hd hf hh hm
    let C : Fin (m*B)→MG:=fun i=>gateChildPad B (f ((pairIndex m B).symm i).1) ((pairIndex m B).symm i).2
    have hC (i:Fin (m*B)):=gateChildPad_bounds (f ((pairIndex m B).symm i).1) B H d
      (hd _) (hf _) (hh _) (hm _) ((pairIndex m B).symm i).2
    obtain ⟨S,U,hU,hcorr⟩:=ih C (fun i=>(hC i).1) (fun i=>(hC i).2.1) (fun i=>(hC i).2.2.1) (fun i=>(hC i).2.2.2)
    let idx (j : Fin m) (i : Fin (gateArity (f j))):Fin (m*B):=
      pairIndex m B (j,Fin.castLE (gateArity_bound (f j) B hb (hf j)) i)
    have hidx (j : Fin m) (i : Fin (gateArity (f j))):C (idx j i)=gateChild (f j) i := by
      unfold C idx
      rw [Equiv.symm_apply_apply]
      unfold gateChildPad
      simp only [Fin.val_castLE,i.isLt,dif_pos]
    let T (j : Fin m) (i:Fin (gateArity (f j))):QueryTree n k:=U (idx j i)
    have hchild (G : Graph n k) (j : Fin m) (i : Fin (gateArity (f j))) :
        evaluate G (T j i)=true↔holds p (I (S.liftGraph G)) (gateChild (f j) i) := by
      rw [show T j i=U (idx j i) from rfl,hcorr,hidx]
    obtain ⟨R,hr,V,hV,hVcorr⟩:=gate_layer_reduction S.source f T (fun j i=>hU (idx j i)) hm hh
      (fun G=>I (S.liftGraph G)) p hchild hl hs hn hroom hscale
    refine ⟨refineSlice S R hr,V,hV,?_⟩
    intro G j
    let G':Completion R:=(completionGraphEquiv R).symm G
    have hg:residualGraph R G'=G:=(completionGraphEquiv R).apply_symm_apply G
    have hc:=hVcorr G' j
    rw [hg] at hc
    exact hc

theorem gate_depth_obstruction (p : Nat) (I : Graph N k→Nat→Nat→Prop)
    (hI:∀ j v,∃ T : QueryTree N k,HeightLE 1 T ∧ ∀ G,evaluate G T=true↔I G j v)
    (root : Fin N) (hb:1≤B) {d n r : Nat} (schedule:DepthSchedule B H k N d N n r)
    (hf : Fin N→MG) (hd:∀ j,depthBound d (hf j)) (hfan:∀ j,fanBound B (hf j))
    (hh:∀ j,smallBound H (hf j)) (hm:∀ j,noMod (hf j)) (hn:2≤n) (hk:r<k) :
    ¬∀ G j,holds p (I G) (hf j)↔Endpoint G root j := by
  intro Hcorr
  obtain ⟨S,T,hT,hcorr⟩:=gate_depth_reduction p I hI root hb schedule hf hd hfan hh hm
  let a:=S.source
  let G0 : Graph n k:=fun _=>Equiv.refl _
  have h0 : Endpoint G0 a a := by
    have he : ∀ j≤k,frame G0 j=Equiv.refl _ := by
      intro j hj
      induction j with
      | zero=>rfl
      | succ j ih=>
        have hi:j<k:=by omega
        rw [←show (⟨j,hi⟩ : Fin k).val=j by rfl,frame_step]
        simp [G0,ih (by omega)]
    unfold Endpoint;rw [he k le_rfl];rfl
  apply endpoint_height_lower G0 (T (S.target a)) a a hn h0 r hk (hT _)
  intro G
  exact (hcorr G _).trans ((Hcorr _ _).trans (S.endpoint G a))

#print axioms gate_depth_reduction
#print axioms gate_depth_obstruction
end
end PaperI.PMM
