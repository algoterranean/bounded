import PaperIConventionalSourceGoodRun
import PaperIConventionalSourceEOF

namespace PaperI.ConventionalSourceMachine
open PNP.Strings PNP.Problems PNP.Intuitionistic.SATArithmetic
open ATG.PaperII PaperI.Native ATG.PaperII.PCMSearchTwin
open PaperI.ConventionalSourceGuard PaperI.ConventionalDecode
open ATG.PaperII.PCMCutoff (iter iter_shift iter_add)
set_option maxHeartbeats 1500000

theorem sign_queue_mod (o p:Bool) : (emission (signQueue o p)).length%3=0 := by cases o <;> cases p <;> decide
theorem close_chunk_mod (o:Bool) : (closeChunk o).length%3=0 := by cases o <;> decide
theorem literal_chunk_mod (o p:Bool) (j:Nat) : (literalChunk o p j).length%3=0 := by
  have hlen:=converted_lit_length (⟨j,p⟩:PNP.Problems.CNF.Literal)
  change (encodeLiteral ⟨j,p⟩).length=3*(CNFEncoding.literal ⟨j,p⟩).length at hlen
  cases o <;> simp [literalChunk,hlen,tokenOpen] <;> omega
theorem stroke_bits_len (j:Nat) : ((List.replicate j tokenStroke).flatten).length=3*j := by
  induction j with
  | zero=>rfl
  | succ j ih=>simp [List.replicate_succ,tokenStroke,ih];omega

def badFinal (z:Config) : Prop := z.state=q ∧ z.output.length%3=1

theorem poison_final (T pos j seen:Nat) (out:Word) (ho:out.length%3=0) :
    badFinal (sourceCfg T q pos j seen (out++[false])) := by
  simp [badFinal,sourceCfg,cfg];omega

theorem bad_run (w:Word) : ∀ (pre:Word) (T seen:Nat) (c:C) (f:F) (out:Word),
    seen≤pre.length → pre.length+w.length≤T → out.length%3=0 →
    (¬∃ g,Decoded seen c f w g) →
    ∃ t,t≤12*w.length+2 ∧
      badFinal (iter (step .search (some (code sourceSpec)) (pre++w))
        (sourceCfg T (tagState (!c.isEmpty)) (pre.length+1) 0 seen out) t) := by
  induction hn:w.length using Nat.strongRecOn generalizing w with
  | ind n ih=>
    intro pre T seen c f out hseen hT ho hb
    cases w with
    | nil =>
      refine ⟨2,by simp,?_⟩
      simp only [List.append_nil]
      rw [source_eof_tag]
      exact poison_final _ _ _ _ _ ho
    | cons a w=>
      cases w with
      | nil=>
        refine ⟨3,by simp at hn;omega,?_⟩
        rw [single_tag_poison]
        exact poison_final _ _ _ _ _ ho
      | cons b rest=>
        have hlit (p:Bool) (ha:a= !p) (hb':b=p) :
          ∃ t,t≤12*(a::b::rest).length+2 ∧
            badFinal (iter (step .search (some (code sourceSpec)) (pre++a::b::rest))
              (sourceCfg T (tagState (!c.isEmpty)) (pre.length+1) 0 seen out) t) := by
          subst a;subst b
          let o:= !c.isEmpty
          have hqueue:=emission_bound (signQueue o p)
          have hmod:(out++emission (signQueue o p)).length%3=0:=by
            have hm:=sign_queue_mod o p
            simp;omega
          cases hp:PrefixCode.parseNat rest with
          | none=>
            let pre':Word:=pre++[!p,p]
            have hpre:pre'.length=pre.length+2:=by simp [pre']
            have he:=PrefixCode.parseNat_none_iff rest |>.mp hp
            have hf:pre++(!p)::p::rest=pre'++List.replicate rest.length true:=by rw [←he];simp [pre']
            refine ⟨2+(emission (signQueue o p)).length+(4*min rest.length seen+2),?_,?_⟩
            · have :=Nat.min_le_left rest.length seen
              simp;omega
            · rw [iter_add _ _ (2+(emission (signQueue o p)).length) _,sign_queue_run]
              rw [hf,show pre.length+3=pre'.length+1 by omega,eof_unary_poison]
              apply poison_final
              rw [List.length_append,stroke_bits_len]
              change ((out++emission (signQueue o p)).length+_)%3=0
              omega
          | some res=>
            obtain ⟨j,tail⟩:=res
            have he:=PrefixCode.parseNat_reconstruct rest j tail hp
            have hlen:=congrArg List.length he
            simp [PrefixCode.encodeNat] at hlen
            by_cases hj:j≤seen
            · have hfail:¬∃ g,Decoded (nextSeen j seen) (⟨j,p⟩::c) f tail g:=by
                rintro ⟨g,hg⟩
                apply hb
                refine ⟨g,?_⟩
                have hh:=Decoded.lit hj hg
                rw [List.append_assoc,he] at hh
                cases p <;> exact hh
              let pre':Word:=pre++[!p,p]++PrefixCode.encodeNat j
              have hpre:pre'.length=pre.length+j+3:=by simp [pre',PrefixCode.encodeNat];omega
              have hnext:nextSeen j seen≤pre'.length:=by unfold nextSeen;split <;> omega
              have hs:seen<T+1:=by omega
              have htpre:pre'.length+tail.length≤T:=by simp at hn;omega
              have htail:tail.length<n:=by simp at hn;omega
              have hmod':(out++literalChunk c.isEmpty p j).length%3=0:=by
                have hm:=literal_chunk_mod c.isEmpty p j
                simp;omega
              obtain ⟨u,hu,hr⟩:=ih tail.length htail tail rfl pre' T (nextSeen j seen) (⟨j,p⟩::c) f
                (out++literalChunk c.isEmpty p j) hnext htpre hmod' hfail
              refine ⟨2+(emission (signQueue o p)).length+(4*j+4+(j+1))+u,?_,?_⟩
              · simp;omega
              · rw [←he,iter_add _ _ (2+(emission (signQueue o p)).length+(4*j+4+(j+1))) _,
                  sign_name_run pre tail o p T j seen out hj hs]
                have hf:pre++(!p)::p::(PrefixCode.encodeNat j++tail)=pre'++tail:=by simp [pre',List.append_assoc]
                rw [hf,show pre.length+j+4=pre'.length+1 by omega]
                simpa [o,tagState] using hr
            · let pre':Word:=pre++[!p,p]
              have hpre:pre'.length=pre.length+2:=by simp [pre']
              have hf:pre++(!p)::p::rest=unarySource pre' j tail:=by
                rw [←he];simp [pre',unarySource,PrefixCode.encodeNat,List.append_assoc]
              refine ⟨2+(emission (signQueue o p)).length+(4*seen+2),?_,?_⟩
              · simp;omega
              · rw [iter_add _ _ (2+(emission (signQueue o p)).length) _,sign_queue_run,
                  hf,show pre.length+3=pre'.length+1 by omega,jump_poison _ _ _ _ _ _ (by omega)]
                apply poison_final
                rw [List.length_append,stroke_bits_len]
                change ((out++emission (signQueue o p)).length+_)%3=0
                omega
        cases a <;> cases b
        · have hfail:¬∃g,Decoded seen [] (c::f) rest g:=by
            rintro ⟨g,hg⟩;exact hb ⟨g,.close hg⟩
          let pre':Word:=pre++[false,false]
          have hpre:pre'.length=pre.length+2:=by simp [pre']
          have hmod:(out++closeChunk c.isEmpty).length%3=0:=by
            have hm:=close_chunk_mod c.isEmpty
            simp;omega
          have hlt:rest.length<n:=by simp at hn;omega
          obtain ⟨u,hu,hr⟩:=ih rest.length hlt rest rfl pre' T seen [] (c::f) (out++closeChunk c.isEmpty)
            (by omega) (by simp at hn;omega) hmod hfail
          refine ⟨2+(emission (closeQueue (!c.isEmpty))).length+u,?_,?_⟩
          · have hm:=emission_bound (closeQueue (!c.isEmpty));simp;omega
          · rw [iter_add _ _ (2+(emission (closeQueue (!c.isEmpty))).length) _,close_queue_run,Bool.not_not]
            have hf:pre++false::false::rest=pre'++rest:=by simp [pre']
            rw [hf,show pre.length+3=pre'.length+1 by omega]
            simpa [tagState] using hr
        · simpa only [hn] using hlit true rfl rfl
        · simpa only [hn] using hlit false rfl rfl
        · cases hc:c.isEmpty
          · refine ⟨3,by simp at hn;omega,?_⟩
            rw [Bool.not_false,open_finish_poison]
            exact poison_final _ _ _ _ _ ho
          · have he:c=[]:=List.isEmpty_iff.mp hc
            subst c
            cases rest with
            | nil=>exact (hb ⟨f,.finish seen f⟩).elim
            | cons b tail =>
              refine ⟨4,by simp at hn;omega,?_⟩
              rw [Bool.not_true,extra_finish_poison]
              exact poison_final _ _ _ _ _ ho

#print axioms sign_queue_mod
#print axioms close_chunk_mod
#print axioms literal_chunk_mod
#print axioms stroke_bits_len
#print axioms poison_final
#print axioms bad_run
end PaperI.ConventionalSourceMachine
