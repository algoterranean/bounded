import Boundary3501
namespace ATG.R3501
open ATG.PaperII ATG.R3477
open NativeERSound2537 (Satisfies Holds)

def triples : List (Bool×Bool×Bool) :=
 [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
  (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

theorem triples_complete (s b t:Bool):(s,b,t)∈triples:=by
 cases s <;> cases b <;> cases t <;> decide

def blocker (i:Nat)(s b t:Bool):List Literal :=
 [⟨2*i,!s⟩,⟨2*i+1,!b⟩,⟨2*i+2,!t⟩]

def pathCNF (e:Nat→Bool→Bool→Bool→Bool)(q:Nat):CNF:=
 [[⟨0,false⟩]] ++ (List.range q).flatMap (fun i=>
 triples.filterMap (fun (s,b,t)=>if e i s b t then none else some (blocker i s b t)))

theorem invalid_blocker_mem (e:Nat→Bool→Bool→Bool→Bool)(q i:Nat)
 (s b t:Bool)(hi:i<q)(he:e i s b t=false):blocker i s b t∈pathCNF e q:=by
 apply List.mem_append_right
 apply List.mem_flatMap.mpr
 refine ⟨i,List.mem_range.mpr hi,?_⟩
 apply List.mem_filterMap.mpr
 exact ⟨(s,b,t),triples_complete s b t,by simp [he]⟩

theorem actual_db_path (e:Nat→Bool→Bool→Bool→Bool)(q:Nat)(v:Nat→Bool)
 (hs:Satisfies v (dbOf (pathCNF e q))):
 v 1=false ∧ ∀i,i<q→e i (v (2*i+1)) (v (2*i+2)) (v (2*i+3))=true:=by
 constructor
 · have hm:([⟨0,false⟩] : List Literal)∈pathCNF e q:=by simp [pathCNF]
   have h:=hs [(1,false)] (List.mem_map.mpr ⟨[⟨0,false⟩],hm,rfl⟩)
   obtain ⟨p,hp,hv⟩:=h
   simp at hp
   subst p
   exact hv
 · intro i hi
   cases he:e i (v (2*i+1)) (v (2*i+2)) (v (2*i+3))
   · let a:=v (2*i+1);let b:=v (2*i+2);let c:=v (2*i+3)
     have hm:=invalid_blocker_mem e q i a b c hi he
     have h:=hs (((blocker i a b c).map (fun l=>(l.zeroBasedName+1,l.positive))))
       (List.mem_map.mpr ⟨_,hm,rfl⟩)
     obtain ⟨p,hp,hv⟩:=h
     simp only [blocker,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hp
     rcases hp with h|h|h
     · subst p;change v (2*i+1)=!a at hv
       change a = !a at hv
       exact False.elim ((show ∀x:Bool, x≠!x by decide) a hv)
     · subst p;change v (2*i+1+1)=!b at hv
       change b = !b at hv
       exact False.elim ((show ∀x:Bool, x≠!x by decide) b hv)
     · subst p;change v (2*i+2+1)=!c at hv
       change c = !c at hv
       exact False.elim ((show ∀x:Bool, x≠!x by decide) c hv)
   · rfl

theorem actual_raw_mask_excludes
 (e:Nat→Bool→Bool→Bool→Bool)(q:Nat)(m:Nat→Bool→Prop)(a:Word)
 (hC:maskClosed (fun i s t=>∃b:Bool,e i s b t=true) m q)
 (h0:m 0 false)(he:∀s,¬m q s):
 RawParser.verify (encodeCNF (pathCNF e q)) a=false:=by
 cases hv:RawParser.verify (encodeCNF (pathCNF e q)) a
 · rfl
 · obtain ⟨bits,_,f,hF,hsem⟩:=(RawParser.verify_iff _ _).mp hv
   have hp:RawParser.parse (encodeCNF (pathCNF e q))=some f:=
     (RawParser.parse_iff _ _).mpr hF
   rw [RawParser.parse_complete] at hp
   have heq:pathCNF e q=f:=Option.some.inj hp
   subst f
   let v:Nat→Bool:=fun j=>bits[j-1]?.getD false
   have hs:Satisfies v (dbOf (pathCNF e q)):=semanticVerify_ER hsem
   obtain ⟨hi,hp⟩:=actual_db_path e q v hs
   have hpath:Path (fun i s t=>∃b:Bool,e i s b t=true)
      (fun i=>v (2*i+1)) q:=by
     intro i h
     refine ⟨v (2*i+2),?_⟩
     have hh:2*(i+1)+1=2*i+3:=by omega
     simpa [hh] using hp i h
   have hb:m 0 (v (2*0+1)):=by simpa [hi] using h0
   exact False.elim (empty_mask_no_path _ _ _ hC he ⟨_,hpath,hb⟩)

#print axioms triples_complete
#print axioms invalid_blocker_mem
#print axioms actual_db_path
#print axioms actual_raw_mask_excludes
end ATG.R3501
