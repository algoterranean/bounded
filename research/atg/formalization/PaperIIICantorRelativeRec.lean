import PaperIIICantorOracleLower

namespace ATG.GuardedResourcePrograms
noncomputable section
open scoped Computability

abbrev OracleFamily := Set (Nat→.Nat)
def Rel (O:OracleFamily) (f:Nat→Nat) : Prop := RecursiveIn O (fun n=>Part.some (f n))

theorem partrec_in_family (O:OracleFamily) {f:Nat→.Nat} (h:Nat.Partrec f) : RecursiveIn O f := by
  induction h with repeat {constructor}
  | pair _ _ h₁ h₂=>exact RecursiveIn.pair h₁ h₂
  | comp _ _ h₁ h₂=>exact RecursiveIn.comp h₁ h₂
  | prec _ _ h₁ h₂=>exact RecursiveIn.prec h₁ h₂
  | rfind _ h₁=>exact RecursiveIn.rfind h₁

theorem rel_prim (O:OracleFamily) {f:Nat→Nat} (hf:Primrec f) : Rel O f :=
  partrec_in_family O (Partrec.nat_iff.mp hf.to_comp.partrec)

theorem rel_comp {O:OracleFamily} {f g:Nat→Nat} (hf:Rel O f) (hg:Rel O g) :
    Rel O (f ∘ g) := by
  unfold Rel at *
  have h:=RecursiveIn.comp hf hg
  have he:(fun n=>(Part.some (g n)).bind (fun m=>Part.some (f m)))=(fun n=>Part.some ((f ∘ g) n)) := by
    funext n
    exact Part.bind_some _ _
  exact he ▸ h

theorem rel_pair {O:OracleFamily} {f g:Nat→Nat} (hf:Rel O f) (hg:Rel O g) :
    Rel O (fun n=>Nat.pair (f n) (g n)) := by
  unfold Rel at *
  have h:=RecursiveIn.pair hf hg
  have he:(fun n=>Nat.pair <$> Part.some (f n) <*> Part.some (g n)) =
    (fun n=>Part.some (Nat.pair (f n) (g n))) := by
    funext n
    simp [seq_eq_bind_map]
  exact he ▸ h

theorem rel_binary {O:OracleFamily} {f g:Nat→Nat} {F:Nat→Nat→Nat}
    (hf:Rel O f) (hg:Rel O g) (hF:Primrec₂ F) :
    Rel O (fun n=>F (f n) (g n)) := by
  have h:=rel_comp (rel_prim O (hF.comp (Primrec.fst.comp Primrec.unpair)
    (Primrec.snd.comp Primrec.unpair))) (rel_pair hf hg)
  simpa [Function.comp_def,Nat.unpair_pair] using h

theorem rel_oracle {O:OracleFamily} {f:Nat→Nat} (hf:(fun n=>Part.some (f n))∈O) :
    Rel O f := RecursiveIn.oracle _ hf

theorem rel_mu {O:OracleFamily} {f:Nat→Nat} (hf:Rel O f)
    (ht:∀ a,∃ n,f (Nat.pair a n)=0) :
    ∃ g:Nat→Nat,Rel O g ∧ ∀ a,f (Nat.pair a (g a))=0 := by
  classical
  let F:=fun a=>Nat.rfind (fun n=>Part.some (f (Nat.pair a n)=0))
  have hR:RecursiveIn O F := by
    have h:=RecursiveIn.rfind hf
    exact h
  have hdom:∀ a,(F a).Dom := by
    intro a
    obtain ⟨n,hn⟩:=ht a
    exact Nat.rfind_dom.mpr ⟨n,by simp [hn],fun {_} _=>Part.some_dom _⟩
  let g:=fun a=>(F a).get (hdom a)
  have he:F=(fun a=>Part.some (g a)) := by
    funext a
    exact Part.eq_some_iff.mpr ⟨hdom a,rfl⟩
  have hg : Rel O g := by
    unfold Rel
    exact he ▸ hR
  refine ⟨g,hg,?_⟩
  intro a
  have h:=Nat.rfind_spec (Part.get_mem (hdom a))
  simpa [F,g] using h

theorem rel_prec {O:OracleFamily} {f H:Nat→Nat} (hf:Rel O f) (hH:Rel O H) :
    Rel O (fun x=>x.unpair.2.rec (f x.unpair.1)
      (fun i a=>H (Nat.pair x.unpair.1 (Nat.pair i a)))) := by
  unfold Rel at *
  have h:=RecursiveIn.prec hf hH
  have he:(fun (x:Nat)=>x.unpair.2.rec (Part.some (f x.unpair.1))
      (fun i IH=>IH.bind (fun a=>Part.some (H (Nat.pair x.unpair.1 (Nat.pair i a)))))) =
    (fun (x:Nat)=>Part.some (x.unpair.2.rec (f x.unpair.1)
      (fun i a=>H (Nat.pair x.unpair.1 (Nat.pair i a))))) := by
    funext x
    obtain ⟨a,n,e⟩ : ∃ a n,Nat.pair a n=x := ⟨x.unpair.1,x.unpair.2,Nat.pair_unpair x⟩
    subst x
    simp only [Nat.unpair_pair]
    induction n with
    | zero=>rfl
    | succ n ih=>
      simp [ih,Part.bind_some]
  have h' : RecursiveIn O (fun (x:Nat)=>x.unpair.2.rec (Part.some (f x.unpair.1))
      (fun i IH=>IH.bind (fun a=>Part.some (H (Nat.pair x.unpair.1 (Nat.pair i a)))))) := by
    exact h
  exact he ▸ h'

#print axioms rel_prim
#print axioms rel_comp
#print axioms rel_pair
#print axioms rel_binary
#print axioms rel_oracle
#print axioms rel_mu
#print axioms rel_prec
end
end ATG.GuardedResourcePrograms
