import PaperIConventionalSourceTagsRun

namespace PaperI.ConventionalSourceMachine
open PNP.Strings PNP.Problems PNP.Intuitionistic.SATArithmetic
open ATG.PaperII PaperI.Native ATG.PaperII.PCMSearchTwin
open PaperI.ConventionalSourceGuard PaperI.ConventionalDecode
open ATG.PaperII.PCMCutoff (iter iter_shift iter_add)
set_option maxHeartbeats 1000000

theorem sign_literal_chunk (o p:Bool) (j:Nat) :
    emission (signQueue o p)++(List.replicate j tokenStroke).flatten++tokenEnd=
      literalChunk (!o) p j := by
  cases o <;> cases p <;> simp [emission,signQueue,literalChunk,encodeLiteral,List.replicate_succ,List.append_assoc]

theorem sign_name_run (pre rest:Word) (o p:Bool) (T j seen:Nat) (out:Word)
    (hj:j≤seen) (hs:seen<T+1) :
    iter (step .search (some (code sourceSpec)) (pre++(!p)::p::(PrefixCode.encodeNat j++rest)))
      (sourceCfg T (tagState o) (pre.length+1) 0 seen out) (2+(emission (signQueue o p)).length+(4*j+4+(j+1)))=
      sourceCfg T 2 (pre.length+j+4) 0 (nextSeen j seen) (out++literalChunk (!o) p j) := by
  rw [iter_add _ _ (2+(emission (signQueue o p)).length) _,sign_queue_run]
  have hf:pre++(!p)::p::(PrefixCode.encodeNat j++rest)=unarySource (pre++[!p,p]) j rest:=by
    simp [unarySource,PrefixCode.encodeNat,List.append_assoc]
  have hpos:(pre++[!p,p]).length+1=pre.length+3:=by simp <;> omega
  rw [hf,←hpos,literal_tail _ j seen T rest _ hj hs]
  simp only [List.length_append,List.length_cons,List.length_nil,nextSeen]
  rw [List.append_assoc,List.append_assoc,←List.append_assoc (emission (signQueue o p)),sign_literal_chunk]
  congr 1 <;> omega

theorem valid_run {seen:Nat} {c:C} {f g:F} {w:BitString}
    (h:Decoded seen c f w g) : ∀ (pre:Word) (T:Nat),seen≤pre.length → pre.length+w.length≤T →
      ∃ t z,t≤12*w.length+1 ∧
        iter (step .search (some (code sourceSpec)) (pre++w))
          (sourceCfg T (tagState (!c.isEmpty)) (pre.length+1) 0 seen (forwardPrefix c f)) t=
        sourceCfg T q ((pre++w).length+1) 0 z (orderedCore g) := by
  induction h with
  | finish seen f =>
    intro pre T hs hT
    refine ⟨3,seen,by simp,?_⟩
    simpa [forwardPrefix] using pair_finish_run pre T seen (orderedCore f)
  | @close seen c f g w h ih =>
    intro pre T hs hT
    let pre':Word:=pre++[false,false]
    have hp:pre'.length=pre.length+2:=by simp [pre']
    obtain ⟨u,z,hu,hr⟩:=ih pre' T (by omega) (by simp at hT;omega)
    refine ⟨2+(emission (closeQueue (!c.isEmpty))).length+u,z,?_,?_⟩
    · have he:=emission_bound (closeQueue (!c.isEmpty))
      simp;omega
    · rw [iter_add _ _ (2+(emission (closeQueue (!c.isEmpty))).length) _,close_queue_run]
      rw [Bool.not_not,close_prefix]
      have he:pre++false::false::w=pre'++w:=by simp [pre']
      rw [he]
      have hp':pre.length+3=pre'.length+1:=by omega
      rw [hp']
      simpa [tagState] using hr
  | @lit seen j p c f g w hj h ih =>
    intro pre T hseen hT
    let pre':Word:=pre++[!p,p]++PrefixCode.encodeNat j
    have hp:pre'.length=pre.length+j+3:=by simp [pre',PrefixCode.encodeNat];omega
    have hhs:seen<T+1:=by omega
    have hf:pre++(VerifierToken.tag p++PrefixCode.encodeNat j++w)=pre++(!p)::p::(PrefixCode.encodeNat j++w):=by
      cases p <;> simp [VerifierToken.tag,List.append_assoc]
    have hff:pre++(!p)::p::(PrefixCode.encodeNat j++w)=pre'++w:=by simp [pre',List.append_assoc]
    have hw:(VerifierToken.tag p++PrefixCode.encodeNat j++w).length=j+3+w.length:=by
      cases p <;> simp [VerifierToken.tag,PrefixCode.encodeNat] <;> omega
    have hn:nextSeen j seen≤pre'.length:=by unfold nextSeen;split <;> omega
    obtain ⟨u,z,hu,hr⟩:=ih pre' T hn (by omega)
    refine ⟨2+(emission (signQueue (!c.isEmpty) p)).length+(4*j+4+(j+1))+u,z,?_,?_⟩
    · have he:=emission_bound (signQueue (!c.isEmpty) p)
      rw [hw];omega
    · rw [hf,iter_add _ _ (2+(emission (signQueue (!c.isEmpty) p)).length+(4*j+4+(j+1))) _,sign_name_run pre w (!c.isEmpty) p T j seen (forwardPrefix c f) hj hhs]
      rw [Bool.not_not,literal_prefix,hff,show pre.length+j+4=pre'.length+1 by omega]
      simpa [tagState] using hr

#print axioms sign_literal_chunk
#print axioms sign_name_run
#print axioms valid_run
end PaperI.ConventionalSourceMachine
