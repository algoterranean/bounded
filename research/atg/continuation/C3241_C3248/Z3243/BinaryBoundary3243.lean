import Std
namespace ATG.BinaryBoundary3243

/-- Binary search on an arbitrary Boolean sequence, not a monotone
one. Return adjacent true-to-false values by retaining endpoints. -/
def narrow (p:Nat→Bool) (z:Nat×Nat) : Nat×Nat :=
  if z.2≤z.1+1 then z else
  let m := (z.1+z.2)/2
  if p m then (m,z.2) else (z.1,m)

def run (p:Nat→Bool) : Nat→Nat×Nat→Nat×Nat
  | 0,z => z
  | k+1,z => run p k (narrow p z)

def good (p:Nat→Bool) (z:Nat×Nat) : Prop :=
  z.1<z.2 ∧ p z.1=true ∧ p z.2=false

theorem narrow_good (p:Nat→Bool) (z:Nat×Nat) (h:good p z) :
    good p (narrow p z) := by
  obtain ⟨l,r⟩:=z
  obtain ⟨hlt,hl,hr⟩:=h
  by_cases hh:r≤l+1
  · simpa [narrow,hh,good] using (show l<r ∧ p l=true ∧ p r=false from ⟨hlt,hl,hr⟩)
  · have hm1:l<(l+r)/2:=by omega
    have hm2:(l+r)/2<r:=by omega
    cases hp:p ((l+r)/2) with
    | false => simp [narrow,hh,hp,good,hm1,hl]
    | true => simp [narrow,hh,hp,good,hm2,hr]

theorem narrow_shrink (p:Nat→Bool) (z:Nat×Nat) (k:Nat)
    (h:z.2-z.1≤2^(k+1)) :
    (narrow p z).2-(narrow p z).1≤2^k := by
  obtain ⟨l,r⟩:=z
  have h' : r-l≤2^k*2 :=by simpa [Nat.pow_succ] using h
  have hpow : 0<2^k:=Nat.two_pow_pos k
  by_cases hh:r≤l+1
  · simp [narrow,hh]; omega
  · cases hp:p ((l+r)/2) with
    | false => simp [narrow,hh,hp];omega
    | true => simp [narrow,hh,hp];omega

theorem run_good (p:Nat→Bool) (k:Nat)(z:Nat×Nat)(h:good p z) :
    good p (run p k z) := by
  induction k generalizing z with
  | zero => exact h
  | succ k ih => exact ih (narrow p z) (narrow_good p z h)

theorem run_shrink (p:Nat→Bool)(k:Nat)(z:Nat×Nat)
    (h:z.2-z.1≤2^k) :
    (run p k z).2-(run p k z).1≤1 := by
  induction k generalizing z with
  | zero => simpa [run] using h
  | succ k ih => exact ih (narrow p z) (narrow_shrink p z k h)

theorem paid_adjacent (p:Nat→Bool)(k:Nat)(l r:Nat)
    (hg:good p (l,r))(hb:r-l≤2^k) :
    let z:=run p k (l,r)
    z.2=z.1+1 ∧ p z.1=true ∧ p (z.1+1)=false := by
  dsimp
  have hv:=run_good p k (l,r) hg
  have hs:=run_shrink p k (l,r) hb
  obtain ⟨hh,h1,h2⟩:=hv
  have he:(run p k (l,r)).2=(run p k (l,r)).1+1:=by omega
  exact ⟨he,h1,he ▸ h2⟩

-- Little-endian actual bit words: the search budget can be exactly
-- the number of physically supplied bits, including harmless zeros.
def bitsVal : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+2*bitsVal bs

theorem bits_paid (bs:List Bool) : bitsVal bs<2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp [bitsVal,Nat.pow_succ] <;> omega

theorem word_boundary (p:Nat→Bool)(bs:List Bool)
    (h0:p 0=true)(hn:p (bitsVal bs)=false) :
    let z:=run p bs.length (0,bitsVal bs)
    z.2=z.1+1 ∧ p z.1=true ∧ p (z.1+1)=false := by
  have hpos:0<bitsVal bs:=by
    by_cases h:bitsVal bs=0
    · rw [h,h0] at hn; contradiction
    · omega
  exact paid_adjacent p bs.length 0 (bitsVal bs) ⟨hpos,h0,hn⟩
    (by simpa using Nat.le_of_lt (bits_paid bs))

#print axioms bits_paid
#print axioms word_boundary
#print axioms narrow_good
#print axioms narrow_shrink
#print axioms run_good
#print axioms run_shrink
#print axioms paid_adjacent
end ATG.BinaryBoundary3243
