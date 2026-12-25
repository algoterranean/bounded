import PaperIPumpingReverse1073

namespace ATG.PaperIPumpingWidth1073
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATG.PaperIPumpingPower1072 ATG.GrammarWidth ATG.GrammarField
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare
open ATGPaperIIICNBarePow ATGPaperIIICNBareRecords ATGPaperIIICNBareLaws

def address (M : Model) (q t v : M.Num) := M.add (M.mul t (suc M (M.add q q))) v
def widthSelector : Formula :=
  let a:=free 0; let q:=free 1; let w:=free 2
  (ex w fun t=>ex (add q q) fun v=>conj [
    eq a (add (mul t (add (add q q) (lit 1))) v),GraphAt cnExp t v]) 0

theorem widthSelector_eval (M : Model) (HV : Satisfies M V0.Axiom) (ns : NEnv M) (ss : SEnv M) :
    Eval M ns ss widthSelector ↔
      ∃ t,M.le t (ns 2) ∧ ∃ v,M.le v (M.add (ns 1) (ns 1)) ∧
        ns 0=address M (ns 1) t v ∧ Rel M cnExp ss t v := by
  let A:=basic_facts M HV ss
  have h1 := nv_one A HV ss
  simp only [widthSelector,ex,conj,eq,add,mul,free,lit,GrammarParseFormula.and,Eval,
    graphAt_eval,ATG.PaperIPumpingModelParse1073.numVal_eq,evalTerm,push,h1,address,suc,and_true,Nat.zero_add]

theorem width_create (M : Model) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
    (q : M.Num) (hq : M.le M.one q) :
    ∃ w z : M.Num,∃ C : M.Str,
      Rel M cnExp ss w z ∧
      Eval M (fun i=>if i=0 then q else if i=1 then w else z) (fun _=>C) widthMatrix := by
  let A:=basic_facts M HV ss
  obtain ⟨w,z,hpow,hqz,hz⟩ := next_power M HV ss q hq
  have hqpos := strict_le_trans A HV ss _ _ _ (one_positive A HV ss) hq
  have hwpos : strict M M.zero w := by
    refine ⟨A.B9 _,?_⟩
    intro he
    have h := cn_functional A HV ss M.zero z M.one (he.symm ▸ hpow) (cn_zero M ss)
    exact hqz.2 (A.B7 _ _ hqz.1 (h.symm ▸ hq))
  let D:=M.add q q
  let k:=suc M D
  let lim:=M.mul (suc M w) k
  let ns : NEnv M := fun i=>if i=0 then q else w
  obtain ⟨C,hC,hsel⟩ := comprehension_of_satisfies M HV widthSelector ns ss lim
  have hbit (t v : M.Num) (ht : M.le t w) (hv : M.le v D) :
      M.bit (address M q t v) C↔Rel M cnExp ss t v := by
    have hi : strict M (address M q t v) lim :=
      rect_inside_general A HV ss t w v k ht ((A.B11 _ _).mp hv)
    rw [hsel _ hi,widthSelector_eval M HV]
    change (∃ t',M.le t' w ∧ ∃ v',M.le v' D ∧
      address M q t v=address M q t' v' ∧ Rel M cnExp ss t' v') ↔ _
    constructor
    · rintro ⟨t',ht',v',hv',he,hg⟩
      obtain ⟨rfl,rfl⟩ := rect_unique_general A HV ss t t' v v' k
        ((A.B11 _ _).mp hv) ((A.B11 _ _).mp hv') he
      exact hg
    · intro h; exact ⟨t,ht,v,hv,rfl,h⟩
  have hw0 : M.le M.zero w := A.B9 _
  have h1D : M.le M.one D := le_trans A HV ss _ _ _ hq (A.B8 _ _)
  have h0bit := (hbit M.zero M.one hw0 h1D).mpr (cn_zero M ss)
  have hzbit := (hbit w z (le_refl A _) hz).mpr hpow
  refine ⟨w,z,C,hpow,?_⟩
  simp only [widthMatrix,V0.lt,V0.iffB,Eval,row,evalTerm,push,if_pos,Nat.one_ne_zero,if_false]
  refine ⟨hqpos,hwpos,hqz,hz,?_,hzbit,?_,?_⟩
  · exact h0bit
  · intro t ht
    obtain ⟨v,hvz,hv⟩ := powers_below A HV ss cnExp (cn_graphLaws M HV ss) w z hpow t ht
    have hvD := le_trans A HV ss _ _ _ hvz hz
    refine ⟨v,hvD,fun x hx=>?_⟩
    constructor
    · intro hb
      exact cn_functional A HV ss t x v ((hbit t x ht hx).mp hb) hv
    · intro he; subst x; exact (hbit t v ht hvD).mpr hv
  · intro t ht hts a ha b hb h
    have ht' := suc_le_of_strict A t w hts
    have hA := (hbit t a ht ha).mp h.1
    have hB := (hbit (suc M t) b ht' hb).mp h.2
    exact cn_functional A HV ss (suc M t) b (M.add a a) hB (cn_forward A HV ss t a hA)

#print axioms widthSelector_eval
#print axioms width_create
end ATG.PaperIPumpingWidth1073
