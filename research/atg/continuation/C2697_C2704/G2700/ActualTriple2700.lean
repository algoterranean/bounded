import NativeSpaced2666
import Mathlib.Tactic.Ring
import Convolve2684
namespace ATG.G2700
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.G2684
noncomputable section

def convolve : List Nat→List Nat→List Nat
  | [],_ => []
  | a::as,bs => addLists (bs.map (fun x=>a*x)) (0::convolve as bs)

theorem conv_exact (B:Nat) (as bs:List Nat) :
    pack B (convolve as bs)=pack B as*pack B bs := by
  induction as with
  | nil=>simp [convolve,pack]
  | cons a as ih=>
    simp only [convolve,pack_addLists,pack_scale,pack,Nat.zero_add,ih,Nat.add_mul]
    ring

def tripleCounts (K L M:Nat):List Nat :=
  convolve (counts L K) (List.replicate M 1)

theorem triple_counts_exact (B K L M:Nat):
    pack B (tripleCounts K L M)=rep B K*rep B L*rep B M := by
  rw [tripleCounts,conv_exact,conv_product]
  rfl

def tripleRaw (B T K L M:Nat):List Nat :=
  let cs:=tripleCounts K L M
  addLists (cs.map (fun c=>(T%B)*c))
    (0::addLists (cs.map (fun c=>((T/B)%B)*c))
      (0::cs.map (fun c=>(T/(B*B))*c)))

theorem raw_exact (B T K L M:Nat) (hb:0<B) :
    pack B (tripleRaw B T K L M)=T*(rep B K*rep B L*rep B M) := by
  unfold tripleRaw
  simp only [pack_addLists,pack_scale,pack,Nat.zero_add,triple_counts_exact]
  have h1:=Nat.mod_add_div T B
  have h2:=Nat.mod_add_div (T/B) B
  have h3:T/B/B=T/(B*B):=Nat.div_div_eq_div_mul T B B
  rw [h3] at h2
  have he:T=T%B+B*((T/B)%B)+B*B*(T/(B*B)):=by
    calc
      T = T%B+B*(T/B) := h1.symm
      _ = T%B+B*((T/B)%B+B*(T/(B*B))) := by rw [h2]
      _ = _ := by ring
  -- replace only the unexpanded template factor, not the nested quotients
  calc
    T%B*(rep B K*rep B L*rep B M)+B*((T/B)%B*(rep B K*rep B L*rep B M)+B*(T/(B*B)*(rep B K*rep B L*rep B M)))
      = (T%B+B*((T/B)%B)+B*B*(T/(B*B)))*(rep B K*rep B L*rep B M):=by ring
    _=_:=by rw [←he]

theorem exact_rep (B n:Nat) : rep B n=D2666.space B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1+B*rep B n=1+B*D2666.space B n
    rw [ih]

/-- Genuine historical formed triple repeat-product. -/
theorem actual_triple_product (g h j n U V W:Nat)
    (hu:U<2^n.size) (hv:V<2^n.size) (hw:W<2^n.size) :
    evalCode .mul ![evalCode .mul ![evalCode D2666.repeatCode (push g ![n,U]),
       evalCode D2666.repeatCode (push h ![n,V])],
       evalCode D2666.repeatCode (push j ![n,W])] =
    pack (2^n.size) (tripleRaw (2^n.size) (U*V*W) g.size h.size j.size) := by
  change evalCode D2666.repeatCode (push g ![n,U])*
    evalCode D2666.repeatCode (push h ![n,V])*
    evalCode D2666.repeatCode (push j ![n,W])=_
  rw [D2666.repeatCode_exact g n U hu,D2666.repeatCode_exact h n V hv,
      D2666.repeatCode_exact j n W hw,
      raw_exact _ _ _ _ _ (Nat.two_pow_pos _),exact_rep,exact_rep,exact_rep]
  ring

#print axioms conv_exact
#print axioms triple_counts_exact
#print axioms raw_exact
#print axioms actual_triple_product
end
end ATG.G2700
