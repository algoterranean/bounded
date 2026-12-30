import PaperII
import Mathlib.Data.Finset.Card
namespace A3046
open ATG.PaperII

theorem cofinal_table (S:Nat→Prop)(hi:InfiniteOn S)(T B:Nat):
    ∃ ls:List Nat,ls.Nodup ∧ ls.length=B ∧ ∀ m∈ls,T<m∧S m:=by
  induction B generalizing T with
  | zero=>exact ⟨[],by simp,by simp,by simp⟩
  | succ B ih=>
    obtain ⟨m,hm,hS⟩:=hi T
    obtain ⟨ls,hn,hl,h⟩:=ih m
    refine ⟨m::ls,List.Nodup.cons (fun he=>Nat.lt_irrefl _ (h m he).1) hn,by simp [hl],?_⟩
    intro k hk
    rcases List.mem_cons.mp hk with rfl|hk
    · exact ⟨hm,hS⟩
    · exact ⟨Nat.lt_trans hm (h k hk).1,(h k hk).2⟩

theorem row_exceeds_bound {W:Type}(V:W→W→Bool)(h:Nat→Nat→W)(g:Nat→W)
    (S:Nat→Prop)(b:Nat→Option Nat)(hc:CountModulus V h g S b)
    (j B:Nat)(hb:b j=some B)(ls:List Nat)(hn:ls.Nodup)(hl:B<ls.length)
    (hv:∀ m∈ls,S m∧V (g m) (h j m)=true):False:=by
  have hh:∃ m,S m∧V (g m) (h j m)=true:=by
    cases ls with
    | nil=>simp at hl
    | cons m ms=>exact ⟨m,hv m (by simp)⟩
  obtain ⟨B',hb',ms,hm,hcap,hall⟩:=hc j hh
  have he:B'=B:=Option.some.inj (hb'.symm.trans hb)
  subst B'
  have hs:ls.toFinset ⊆ ms.toFinset:=by
    intro n hN
    rw [List.mem_toFinset] at hN ⊢
    exact hall n (hv n hN).1 (hv n hN).2
  have hh:=Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hn,List.toFinset_card_of_nodup hm] at hh
  omega

#print axioms cofinal_table
#print axioms row_exceeds_bound
end A3046
