import PaperIIPCMRawFrameRegenerate
set_option maxHeartbeats 700000
namespace ATG.PaperII.PCMRawFramePolyBound
open PaperI.Native SourceModel
open PCMRawFrameRegenerate PCMRawFrameCleanAdapter PCMRawFrameComplete

def e (G H:Routine):Nat:=G.degree+H.degree+1
def deg (d:Nat)(G H:Routine):Nat:=(d+1)*e G H
def cW (r:Nat)(G H:Routine):Nat:=2*r+2+2*G.coeff+2*H.coeff+15
def cF (r:Nat)(G H:Routine):Nat:=4*r+4+6*G.coeff+6*H.coeff+40
def coeff (d r:Nat)(G H:Routine):Nat:=
  4*H.coeff+cF r G H+4*cW r G H+5*(cW r G H)^d+20

theorem cap_poly (d r:Nat)(G H:Routine)(x:Word):
    cap d r G H x≤coeff d r G H*(x.length+2)^deg d G H:=by
  let b:=x.length+2
  let E:=e G H
  let B:=b^E
  let C:=b^(deg d G H)
  let f:=value G x
  let a:=value H x
  let w:=query r x.length f a
  have hb:1≤b:=by dsimp [b];omega
  have hE:1≤E:=by dsimp [E,e];omega
  have hB:1≤B:=Nat.pow_pos (by omega)
  have hC:1≤C:=Nat.pow_pos (by omega)
  have hEC:E≤deg d G H:=by unfold deg;change E≤(d+1)*E;rw [Nat.add_mul];simp
  have hBC:B≤C:=Nat.pow_le_pow_right hb hEC
  have hED:E*d≤deg d G H:=by unfold deg;change E*d≤(d+1)*E;rw [Nat.add_mul,Nat.mul_comm d E];simp
  have hX:x.length≤B:=by
    have hp:=Nat.pow_le_pow_right hb hE
    change b^1≤B at hp
    simp only [pow_one] at hp
    dsimp [b] at hp;omega
  have hGd:G.degree≤E:=by dsimp [E,e];omega
  have hHd:H.degree≤E:=by dsimp [E,e];omega
  have hG:firstTime G x≤G.coeff*B:=
    (firstTime_spec G x).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hGd))
  have hH:firstTime H x≤H.coeff*B:=
    (firstTime_spec H x).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hHd))
  have hf:f.length≤G.coeff*B:=(value_length G x).trans hG
  have ha:a.length≤H.coeff*B:=(value_length H x).trans hH
  have hw:w.length+2≤cW r G H*B:=by
    dsimp [w]
    rw [query_length]
    have hr:2*r≤(2*r)*B:=by exact Nat.le_mul_of_pos_right _ (by omega)
    have h15:15≤15*B:=Nat.le_mul_of_pos_right _ (by omega)
    unfold cW
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    nlinarith
  have hframe:frameTime r x.length f a≤cF r G H*B:=by
    have ht:=frameTime_bound r x.length f a
    have hr:4*r≤(4*r)*B:=Nat.le_mul_of_pos_right _ (by omega)
    have h40:40≤40*B:=Nat.le_mul_of_pos_right _ (by omega)
    unfold cF
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
    nlinarith
  have hp:(w.length+2)^d≤(cW r G H)^d*C:=by
    refine (Nat.pow_le_pow_left hw d).trans ?_
    rw [Nat.mul_pow,←pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb hED)
  have hHC:firstTime H x≤H.coeff*C:=hH.trans (Nat.mul_le_mul_left _ hBC)
  have hWC:w.length+2≤cW r G H*C:=hw.trans (Nat.mul_le_mul_left _ hBC)
  have hFC:frameTime r x.length f a≤cF r G H*C:=hframe.trans (Nat.mul_le_mul_left _ hBC)
  have h20:20≤20*C:=Nat.le_mul_of_pos_right _ (by omega)
  have hcap:cap d r G H x=4*firstTime H x+frameTime r x.length f a+4*w.length+5*(w.length+2)^d+20:=by
    unfold cap elapsedBound
    dsimp [f,a,w]
    omega
  rw [hcap]
  change _≤coeff d r G H*C
  unfold coeff
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul]
  nlinarith

#print axioms cap_poly
end ATG.PaperII.PCMRawFramePolyBound
