import Packet2966
import PNP.Complexity.OracleSeparation
import Mathlib.Tactic.Linarith
namespace A2966
open PNP.TM PNP.Complexity PaperI.Native ATG.PaperII.Loader A2958
open PaperI.ConventionalInit
open ATG.PaperII (Word)
noncomputable section
set_option maxHeartbeats 1200000

def slack (p:Polynomial) := p.length+Oracle.coefSum p+20

theorem dynamic_clock_bound (p:Polynomial) (n t d:Nat) (hd:0<d) (ht:t≤(n+2)^d) :
    p.eval n + initializerTime n 1 + costSum n t + 1 ≤ (n+2)^(2*d+slack p) := by
  let b:=n+2
  let S:=b^d
  let a:=p.length+Oracle.coefSum p
  have hb:2≤b:=by dsimp [b];omega
  have hS:b≤S:=Nat.le_self_pow (by omega) _
  have hS1:1≤S:=by omega
  have hcoef:Oracle.coefSum p≤b^(Oracle.coefSum p):=by
    have h0:Oracle.coefSum p<2^(Oracle.coefSum p):=Nat.lt_two_pow_self
    exact Nat.le_trans (Nat.le_of_lt h0) (Nat.pow_le_pow_left hb _)
  have hp : p.eval n≤b^a:=by
    have h:=Oracle.eval_le_coefSum_mul_pow p n
    have h' := Nat.mul_le_mul hcoef (Nat.pow_le_pow_left (show n+1≤b by dsimp [b];omega) p.length)
    rw [←Nat.pow_add,Nat.add_comm (Oracle.coefSum p)] at h'
    exact Nat.le_trans h h'
  have hinit : initializerTime n 1≤1000*b^2:=by
    unfold initializerTime replaceTime
    dsimp [b]
    nlinarith
  have hrow : rowCost (n+1+t)≤1000*(n+t+2):=by
    unfold rowCost replaceTime
    omega
  have hrow' : rowCost (n+1+t)≤2000*S:=by
    dsimp [S,b] at *
    omega
  have hcost : costSum n t≤2000*S^2:=by
    have h := Nat.mul_le_mul ht hrow'
    change t*rowCost (n+1+t)≤S*(2000*S) at h
    rw [Nat.pow_two]
    rw [Nat.mul_left_comm S 2000 S] at h 
    exact Nat.le_trans (costSum_bound n t) h
  have hinit' : initializerTime n 1≤1000*S^2:=
    Nat.le_trans hinit (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hS _))
  have hpa : b^a≤b^(2*d+a):=Nat.pow_le_pow_right (by omega) (by omega)
  have hs2 : S^2≤b^(2*d+a):=by
    dsimp [S]
    rw [←Nat.pow_mul,Nat.mul_comm d 2]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hp1:1≤b^(2*d+a):=Nat.pow_pos (by omega)
  have hh: p.eval n+initializerTime n 1+costSum n t+1≤3002*b^(2*d+a):=by
    have h1:=Nat.le_trans hp hpa
    have h2:=Nat.le_trans hinit' (Nat.mul_le_mul_left 1000 hs2)
    have h3:=Nat.le_trans hcost (Nat.mul_le_mul_left 2000 hs2)
    omega
  have h20 : 3002≤b^20:=Nat.le_trans (by decide : 3002≤2^20) (Nat.pow_le_pow_left hb _)
  have hfin:=Nat.mul_le_mul_right (b^(2*d+a)) h20
  rw [←Nat.pow_add] at hfin
  have he:20+(2*d+a)=2*d+slack p:=by unfold slack a;omega
  rw [he] at hfin
  exact Nat.le_trans hh hfin

/-- Exact target ordinary Q packets from each genuine native first terminal.
One common transformed degree is used across all queries for fixed p,d. -/
theorem native_to_ordinary_packets :
  ∃ n,∃ M:TM n,∃ p:Polynomial,∀ (C:Code)
    (hc:parseMarked .decision (markedCode .decision C)=some C)
    (d:Nat) (hd:0<d) (F challenge assignment:Word)
    (t:Nat) (Z:List PaperI.Native.Config) (hZ:firstTerminalRows .decision C F t Z)
    (hcap:t≤(F.length+2)^d),
    let yes:=decide ((Z.getD t (PaperI.Native.initial .decision (some C) t)).state=C.q)
    (if yes then ATG.PaperII.RawParser.verify (mark F) assignment
      else !ATG.PaperII.RawParser.verify (mark F) challenge)=true →
    ∃ c:OrdinaryCert,c.degree=2*d+slack p ∧ c.yes=yes ∧
      checkOrdinaryQ (serialize (PNP.TM.seq (PNP.TM.seq M initializer) (physicalCaller C)))
        (mark F) (degreeWord (2*d+slack p)) challenge c=true := by
  obtain ⟨n,M,p,hM⟩:=actual_dynamic_simulation
  refine ⟨n,M,p,?_⟩
  intro C hc d hd F challenge assignment t Z hZ hcap yes hv
  obtain ⟨k,hk,hstate⟩:=hM F C hc t Z hZ
  let O:=PNP.TM.seq (PNP.TM.seq M initializer) (physicalCaller C)
  have htstate : (steps O (initConfig O F) k).state=.halted (if yes then .accept else .reject) := by
    simpa [yes,O] using hstate
  obtain ⟨i,hi,hik,his⟩:=actual_first_exists O F k yes htstate
  have hip : i≤(F.length+2)^(2*d+slack p) :=
    Nat.le_trans hik (Nat.le_trans hk (dynamic_clock_bound p F.length t d hd hcap))
  obtain ⟨c,_,hdeg,hyes,hQ⟩:=ordinary_packet_exists O F challenge assignment i
    (2*d+slack p) yes hi (by omega) hip his hv
  exact ⟨c,hdeg,hyes,hQ⟩

#print axioms dynamic_clock_bound
#print axioms native_to_ordinary_packets
end
end A2966
