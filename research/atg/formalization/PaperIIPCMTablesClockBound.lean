import PaperIIPCMTablesBudget
/-! Arithmetic envelope for the actual repeated table controller under
construction. Each real source prefix lies within L and its physical
simulation is ≤L(40L+152); all scans/reset/head movements have their
separate linear bounds. This only supplies the common fixed-degree
envelope, not the still missing cyclic phase controller. -/
namespace ATG.PaperII.PCMTablesClockBound

theorem perEntry (L n m i:Nat) (hL:1≤L) (hn:n≤L) (hm:m≤L) (hi:i≤L) :
    n*(40*L+152)+(8*L+20)+(2*m+1)+(2*m+4)+3+(2*m+1)+(2*m+4)+
      (20*L+56)+(8*L+20)+(2*i+6)+2≤40*L*L+250*L+120 := by
  have h:=Nat.mul_le_mul_right (40*L+152) hn
  have he:L*(40*L+152)=40*L*L+152*L:=by
    rw [Nat.mul_add,Nat.mul_comm L (40*L),Nat.mul_comm L 152]
  rw [he] at h
  omega

theorem fixed_entry_bound (b d:Nat) (hb:2≤b) :
    let L:=b^d
    40*L*L+250*L+120≤b^(2*d+10) := by
  intro L
  have hp:1≤L:=Nat.one_le_pow _ _ (by omega)
  have h1:L≤L*L:=by
    simpa using Nat.mul_le_mul_right L hp
  have h2:1≤L*L:=by exact hp.trans h1
  have h3:410≤b^10:=(show 410≤2^10 by decide).trans (Nat.pow_le_pow_left hb 10)
  have hm:=Nat.mul_le_mul_right (L*L) h3
  have he:b^(2*d+10)=b^10*(L*L):=by
    dsimp [L]
    rw [Nat.pow_add,Nat.mul_comm (b^(2*d)),show 2*d=d+d by omega,Nat.pow_add]
  rw [he,Nat.mul_assoc 40 L L]
  omega

theorem fixed_batch_bound (b d n:Nat) (hb:2≤b) (hn:n+1≤b) :
    let L:=b^d
    (n+1)*(40*L*L+250*L+120)≤b^(2*d+11) := by
  intro L
  have h:=fixed_entry_bound b d hb
  dsimp only at h
  calc
    _≤b*(40*L*L+250*L+120):=Nat.mul_le_mul_right _ hn
    _≤b*b^(2*d+10):=Nat.mul_le_mul_left _ h
    _=b^(2*d+11):=by
      calc
        _=b^(2*d+10)*b:=Nat.mul_comm _ _
        _=b^((2*d+10)+1):=(Nat.pow_succ _ _).symm
        _=b^(2*d+11):=by congr 1
#print axioms perEntry
#print axioms fixed_entry_bound
#print axioms fixed_batch_bound
end ATG.PaperII.PCMTablesClockBound
