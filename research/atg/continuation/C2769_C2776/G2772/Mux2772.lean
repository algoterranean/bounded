import Inline2772
namespace ATG.G2772.Mux
open ATG.G2732 ATG.G2772

def addrNat : List Bool→Nat
  | []=>0
  | b::bs=>b.toNat+2*addrNat bs

theorem addr_bound (bs:List Bool):addrNat bs<2^bs.length:=by
  induction bs with
  | nil=>simp [addrNat]
  | cons b bs ih=>simp only [addrNat,List.length_cons,Nat.pow_succ];cases b <;> simp <;> omega

theorem pair_read (xs:List Bool)(b:Bool)(k:Nat)(h:2*k+1<xs.length):
    read (pairReduce b xs) k=read xs (2*k+b.toNat):=by
  match xs with
  | []=>simp at h
  | [_]=>simp at h
  | a::c::xs=>
    cases k with
    | zero=>cases b <;> rfl
    | succ k=>
      have hh:2*k+1<xs.length:=by simp at h;omega
      have he:2*(k+1)+b.toNat=2*k+b.toNat+2:=by omega
      rw [he]
      change read (pairReduce b xs) k=read xs (2*k+b.toNat)
      exact pair_read xs b k hh
termination_by xs.length

def muxEval : List Bool→List Bool→Bool
  | [],xs=>read xs 0
  | b::bs,xs=>muxEval bs (pairReduce b xs)

theorem mux_exact (bits xs:List Bool)(h:xs.length=2^bits.length):muxEval bits xs=read xs (addrNat bits):=by
  induction bits generalizing xs with
  | nil=>rfl
  | cons b bs ih=>
    have hlen:(pairReduce b xs).length=2^bs.length:=by
      rw [reduce_length,h,List.length_cons,Nat.pow_succ,Nat.mul_div_cancel _ (by decide : 0<2)]
    rw [muxEval,ih _ hlen]
    have hh:2*addrNat bs+1<xs.length:=by
      rw [h,List.length_cons,Nat.pow_succ]
      have hb:=addr_bound bs;omega
    rw [pair_read _ _ _ hh,addrNat]
    congr 1;omega

-- A complete balanced literal mux tree on 2^q leaves has 2^q−1 nodes.
-- Constant simplification and identical-subtree sharing only decrease this.
def muxNodes : Nat→Nat
  | 0=>0
  | q+1=>2^q+muxNodes q

theorem node_exact (q:Nat):muxNodes q+1=2^q:=by
  induction q with
  | zero=>rfl
  | succ q ih=>rw [muxNodes,Nat.pow_succ];omega

#print axioms addr_bound
#print axioms pair_read
#print axioms mux_exact
#print axioms node_exact
end ATG.G2772.Mux
