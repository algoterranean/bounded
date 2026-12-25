import Mathlib.Tactic.FinCases
import BinaryPVGrammarIndependence
import BinaryPVSortedRep
import GrammarVPVNamed

namespace ATG.BinaryPVNamedTerm1070
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVFOL ATG.BinaryPVCompositional
open ATG.BinaryPVBaseAxioms ATG.BinaryPVGrammarIndependence ATG.BinaryPVSortedRep
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.GrammarCut ATG.PowerGrammarHorizon
open ATG.GrammarVPVNamed ATG.GrammarRecords ATG.GrammarCYKAlgorithm ATG.GrammarBundleCut
open Filter
noncomputable section
set_option maxHeartbeats 1500000

structure Names where
  v : BinaryPVFormation.Code 1
  m : BinaryPVFormation.Code 1
  c : BinaryPVFormation.Code 2
  p : BinaryPVFormation.Code 1
  hv : Rep v valid
  hm : Rep m marked
  hc : Rep c cyk
  hp : Rep p p2

def sentence (N:Names):Form 0 :=
  .not (.some (.and
    (.eq (len (.app N.v (fun _=>.var 0))) ATG.BinaryPVBaseAxioms.one)
    (.all (.imp (.eq (len (.app N.m (fun _=>.var 0))) ATG.BinaryPVBaseAxioms.one)
      (.eq (len (.app N.c ![.var 1,.var 0])) (len (.app N.p (fun _=>.var 0))))))))

def su (c:BinaryPVFormation.Code 1)(a:Nat):Nat := (evalCode c (fun _=>a)).size
def sb (c:BinaryPVFormation.Code 2)(a b:Nat):Nat := (evalCode c ![a,b]).size
def cu (c:BinaryPVFormation.Code 1)(a:BNum):BNum := cutCode .len (fun _=>cutCode c (fun _=>a))
def cb (c:BinaryPVFormation.Code 2)(a b:BNum):BNum := cutCode .len (fun _=>cutCode c ![a,b])

theorem cu_seq (c:BinaryPVFormation.Code 1)(f:Nat→Nat)(hf:Retained f):
    (cu c (ofRetained f hf)).val=ofSeq (fun i=>su c (f i)) := by
  unfold cu
  let y := fun i=>evalCode c (fun _=>f i)
  have hy : Retained y := code_good c _ (fun _=>hf)
  have h : cutCode c (fun _=>ofRetained f hf)=ofRetained y hy := by
    apply Subtype.ext
    exact cutCode_seq c (fun _=>f) (fun _=>hf)
  rw [h,cutCode_seq .len (fun _=>y) (fun _=>hy)]
  rfl

theorem cb_seq (c:BinaryPVFormation.Code 2)(f g:Nat→Nat)(hf:Retained f)(hg:Retained g):
    (cb c (ofRetained f hf) (ofRetained g hg)).val=ofSeq (fun i=>sb c (f i) (g i)) := by
  let x : Fin 2→Nat→Nat := ![f,g]
  have hx : ∀ j,Retained (x j) := by
    intro j; fin_cases j <;> assumption
  have he : (![ofRetained f hf,ofRetained g hg] : Fin 2→BNum)=fun j=>ofRetained (x j) (hx j) := by
    funext j; fin_cases j <;> rfl
  unfold cb
  rw [he]
  let y := fun i=>evalCode c (fun j=>x j i)
  have hy : Retained y := code_good c x hx
  have he' : cutCode c (fun j=>ofRetained (x j) (hx j))=ofRetained y hy := by
    apply Subtype.ext; exact cutCode_seq c x hx
  rw [he',cutCode_seq .len (fun _=>y) (fun _=>hy)]
  congr 1
  funext i
  change (evalCode c (fun j=>x j i)).size=(evalCode c ![f i,g i]).size
  congr 1
  congr 1
  funext j; fin_cases j <;> rfl


theorem env_pair (M:Structure)(g f:M.Carrier) :
    (fun j=>BinaryPVFOL.value M (![Term.var 1,Term.var 0] j) (extend f (extend g (Fin.elim0 : Fin 0→M.Carrier)))) = ![g,f] := by
  funext j; fin_cases j <;> rfl

theorem standard (N:Names):Holds standardStructure Fin.elim0 (sentence N) := by
  simp only [sentence,Holds,one_value,BinaryPVFOL.value,len,env_pair]
  change ¬ ∃ g:Nat,su N.v g=1 ∧ ∀ f:Nat,su N.m f=1→sb N.c g f=su N.p f
  rintro ⟨g,hg,h⟩
  apply std_false
  refine ⟨decode .str g,?_,?_⟩
  · exact (N.hv (fun _=>g)).symm.trans hg
  · intro F hF
    let f := decodeBits F.val
    have hf : decode .str f=F := by
      apply Subtype.ext
      exact decode_canon_bits F.val F.property
    have hm : su N.m f=1 := by
      rw [show su N.m f=marked.run ![decode .str f] from N.hm (fun _=>f),hf]
      exact hF
    have he := h f hm
    have hv : sb N.c g f=cyk.run ![decode .str g,decode .str f] := by
      rw [show sb N.c g f=cyk.run (decodeEnv _ ![g,f]) from N.hc ![g,f]]
      congr 1; funext j; fin_cases j <;> rfl
    rw [hv,show su N.p f=p2.run ![decode .str f] from N.hp (fun _=>f),hf] at he
    exact he

def gf (i:Nat):Nat := decodeBits (gseq i).val
theorem gf_decode (i:Nat):decode .str (gf i)=gseq i := by
  apply Subtype.ext
  exact decode_canon_bits _ (gseq i).property
theorem gf_retained : Retained gf := by
  unfold Retained
  have he : (fun i=>(gf i).size)=(fun i=>(code (depth i)).length) := by
    funext i
    rw [←Nat.size_eq_bits_len,show (gf i).bits=(gseq i).val from congrArg Subtype.val (gf_decode i)]
    rfl
  rw [he]
  exact literal_grammar_retained

theorem cut (N:Names):¬Holds cutStructure Fin.elim0 (sentence N) := by
  simp only [sentence,Holds,one_value,BinaryPVFOL.value,len,env_pair]
  change ¬¬∃ g:BNum, cu N.v g=cutStructure.func .succ (fun _=>cutStructure.func .zero Fin.elim0) ∧
    ∀ f:BNum,cu N.m f=cutStructure.func .succ (fun _=>cutStructure.func .zero Fin.elim0)→cb N.c g f=cu N.p f
  rw [cut_zero_one.2]
  apply not_not.mpr
  refine ⟨ofRetained gf gf_retained,?_,?_⟩
  · apply Subtype.ext
    rw [cu_seq]
    change ofSeq _=ofSeq (fun _=>1)
    apply Quotient.sound
    apply Filter.Eventually.of_forall
    intro i
    change su N.v (gf i)=1
    rw [show su N.v (gf i)=valid.run ![decode .str (gf i)] from N.hv (fun _=>gf i),gf_decode]
    change bnum ((decodeGrammar (code (depth i))).isSome)=1
    simp [bnum,code_decodes _ (depth_pos i)]
  · intro F hm
    let r := rep F.val
    have hr := retained_rep F
    have hF : F=ofRetained r hr := Subtype.ext (rep_exact F.val).symm
    rw [hF] at hm ⊢
    have hm' := congrArg Subtype.val hm
    rw [cu_seq] at hm'
    have he : ∀ᶠ i in (U:Filter Nat),su N.m (r i)=1 := Quotient.exact hm'
    have hb : ∀ᶠ i in (U:Filter Nat),0<(r i).bits.length := he.mono fun i hi=>by
      rw [show su N.m (r i)=marked.run ![decode .str (r i)] from N.hm (fun _=>r i)] at hi
      change bnum (decide (0<(r i).bits.length))=1 at hi
      by_contra h
      simp [bnum,h] at hi
    obtain ⟨k,hk⟩ := hr
    have hh := ((leM_seq _ _).mp hk).and (polynomial_below_grammar_horizon k)
    apply Subtype.ext
    rw [cb_seq,cu_seq]
    apply Quotient.sound
    exact (hb.and hh).mono fun i h=>by
      change sb N.c (gf i) (r i)=su N.p (r i)
      have hbits : (r i).size=(r i).bits.length := (Nat.size_eq_bits_len _).symm
      have hv : sb N.c (gf i) (r i)=cyk.run ![decode .str (gf i),decode .str (r i)] := by
        rw [show sb N.c (gf i) (r i)=cyk.run (decodeEnv _ ![gf i,r i]) from N.hc ![gf i,r i]]
        congr 1; funext j; fin_cases j <;> rfl
      rw [hv,gf_decode,show su N.p (r i)=p2.run ![decode .str (r i)] from N.hp (fun _=>r i)]
      let s := (r i).bits
      let n := s.length-1
      have hn : s.length=n+1 := by dsimp [n,s]; omega
      have horizon : n<2^(depth i+1) := by
        have hlen : (r i).bits.length ≤ (i+2)^k := hbits.symm.trans_le h.2.1
        dsimp [n,s]; omega
      have hRec : recognizes (code (depth i)) s n ↔
          ATG.TwoSorted.Eval stdModel (fun _=>n) (fun _=>s) P2Raw := by
        rw [grammar_recognition _ _ _ (depth_pos i),P2Raw_standard]
        constructor
        · rintro ⟨h1,h2,⟨j,hj,hj'⟩,h3⟩
          exact ⟨h1,h2,⟨j,hj'⟩,h3⟩
        · rintro ⟨h1,h2,⟨j,hj⟩,h3⟩
          refine ⟨h1,h2,⟨j,?_,hj⟩,h3⟩
          by_contra h'
          have hp := Nat.pow_le_pow_right (by decide : 0<2) (show depth i+1≤j by omega)
          omega
      exact congrArg bnum ((decisions_agree (code (depth i)) s n).mpr hRec)

theorem independent (N:Names):¬Provable (sentence N) ∧ ¬Provable (.not (sentence N)) :=
  independence _ (standard N) (cut N)

#print axioms cu_seq
#print axioms cb_seq
#print axioms standard
#print axioms cut
#print axioms independent
end
end ATG.BinaryPVNamedTerm1070
