import PaperIISourceSerialRun
/-! Actual ordinary two-work-tape source concatenation, hence closure
under unary encoded addition for the full covered Routine hull. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceSerialPlus
open PaperI.Native ATG.PaperII.SourceModel ATG.PaperII.FairProducer ATG.PaperII.SourceOutputRoutine
open ATG.PaperII.SourceSerialPhase ATG.PaperII.SourceSerialRun
open ATG.PaperII ATG.PaperII.SaturatedSourceHull ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.LiteralVPVSourceHull ATG.GrammarVPVFormation ATG.GrammarVPVSorted
abbrev Bits := PaperI.Native.Bits

def serialCoeff (P Q:Routine) := 16*P.coeff+4*Q.coeff+32
def serialDegree (P Q:Routine) := max P.degree Q.degree+1
def cap (P Q:Routine) (x:Bits) := serialCoeff P Q*(x.length+2)^(serialDegree P Q)

theorem cap_room (P Q:Routine) (x:Bits) :
    16*firstTime P x+4*firstTime Q x+x.length+18≤cap P Q x ∧
    2*firstTime P x+2≤cap P Q x ∧ 2*firstTime Q x+2≤cap P Q x := by
  let b:=x.length+2
  let L:=b^(serialDegree P Q)
  have hb:2≤b:=by dsimp [b];omega
  have hp:b^P.degree≤L:=Nat.pow_le_pow_right (by omega : 0<b) (by unfold serialDegree;omega)
  have hq:b^Q.degree≤L:=Nat.pow_le_pow_right (by omega : 0<b) (by unfold serialDegree;omega)
  have hL:b≤L:=by
    have h:=Nat.pow_le_pow_right (by omega : 0<b) (show 1≤serialDegree P Q by unfold serialDegree;omega)
    simpa using h
  have hP:firstTime P x≤P.coeff*L:=(firstTime_spec P x).1.trans (Nat.mul_le_mul_left _ hp)
  have hQ:firstTime Q x≤Q.coeff*L:=(firstTime_spec Q x).1.trans (Nat.mul_le_mul_left _ hq)
  have h18:x.length+18≤32*L:=by dsimp [b] at hL;omega
  have hpc:16*firstTime P x≤16*(P.coeff*L):=Nat.mul_le_mul_left _ hP
  have hqc:4*firstTime Q x≤4*(Q.coeff*L):=Nat.mul_le_mul_left _ hQ
  have he:cap P Q x=16*(P.coeff*L)+4*(Q.coeff*L)+32*L:=by
    unfold cap serialCoeff
    change (16*P.coeff+4*Q.coeff+32)*L=_
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc]
  rw [he]
  omega

def concat (P Q:Routine) : Routine where
  code:=PCMSearchTwin.code (serial P Q)
  legal:=PCMSearchTwin.code_legal _
  coeff:=serialCoeff P Q
  degree:=serialDegree P Q
  stops:=by
    intro x
    let T:=cap P Q x
    obtain ⟨hb,hp,hq⟩:=cap_room P Q x
    obtain ⟨t,ht,hterm,_⟩:=serial_run P Q x T hp hq
    have hT:t≤T:=ht.trans hb
    have he:=frozen_iter (PCMSearchTwin.code (serial P Q)) x
      (initial .search (some (PCMSearchTwin.code (serial P Q))) T) t (T-t) (Nat.le_of_eq hterm.symm)
    rw [show t+(T-t)=T by omega] at he
    change (serial P Q).q≤(iterate (step .search (some (PCMSearchTwin.code (serial P Q))) x)
      (initial .search (some (PCMSearchTwin.code (serial P Q))) T) T).state
    rw [he,hterm]

theorem concat_value (P Q:Routine) (x:Bits) : value (concat P Q) x=value P x++value Q x := by
  let T:=cap P Q x
  obtain ⟨hb,hp,hq⟩:=cap_room P Q x
  obtain ⟨t,ht,hterm,hout⟩:=serial_run P Q x T hp hq
  have hf:firstTime (concat P Q) x≤t:=by
    by_contra h
    have hh:=actual_live (concat P Q) x T (firstTime_spec (concat P Q) x).1 t (by omega)
    exact Nat.not_lt_of_ge (Nat.le_of_eq hterm.symm) hh
  have he:=frozen_iter (concat P Q).code x (initial .search (some (concat P Q).code) T)
    (firstTime (concat P Q) x) (t-firstTime (concat P Q) x)
    (actual_stop (concat P Q) x T (firstTime_spec (concat P Q) x).1)
  rw [show firstTime (concat P Q) x+(t-firstTime (concat P Q) x)=t by omega] at he
  exact (congrArg Config.output he).symm.trans hout

theorem concat_rep (U:Large Bits) (g:Nat→Routine) (hg:Covers g) (f h:Bits→Bits)
    (hf:Represented U g f) (hh:Represented U g h) :
    Represented U g (fun x=>f x++h x) := by
  obtain ⟨i,hi⟩:=hf
  obtain ⟨j,hj⟩:=hh
  obtain ⟨k,hk⟩:=hg (concat (g i) (g j))
  refine ⟨k,U.mono ?_ (U.inter hi hj)⟩
  intro x hx
  change f x++h x=value (g k) x
  rw [hk,concat_value,hx.1,hx.2]

theorem plus_rep (U:Large Bits) (g:Nat→Routine) (hg:Covers g) (f h:Bits→Nat)
    (hf:RepresentedNat U g f) (hh:RepresentedNat U g h) :
    RepresentedNat U g (fun x=>f x+h x) := by
  have hc:=concat_rep U g hg _ _ hf hh
  apply rep_saturate U g hc
  apply U.mono _ U.whole
  intro x _
  exact List.replicate_add _ _ _

theorem plus_closed (U:Large Bits) (g:Nat→Routine) (hg:Covers g) :
    ClosedOp U g (realizeCode Code.plus) := by
  intro r hr
  exact plus_rep U g hg _ _ (hr 0) (hr 1)

#print axioms cap_room
#print axioms concat_value
#print axioms concat_rep
#print axioms plus_rep
#print axioms plus_closed
end ATG.PaperII.SourceSerialPlus
