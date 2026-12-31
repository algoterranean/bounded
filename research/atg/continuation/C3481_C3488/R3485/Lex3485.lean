import Width3485
namespace ATG.R3485
open ATG.PaperII ATG.R3469
theorem along_append (test:Word→Bool)(p a b:Word):
 along test p (a++b) ↔ along test p a ∧ along test (p++a) b:=by
 induction a generalizing p with
 | nil=>simp [along]
 | cons c cs ih=>
   simp only [List.cons_append,along]
   rw [ih (p++[c])]
   simp [List.append_assoc, and_assoc]

theorem walk_path (test:Word→Bool)(n:Nat)(p:Word):
 ∃r:Word,r.length=n ∧ walk test n p=p++r ∧ along test p r:=by
 induction n generalizing p with
 | zero=>exact ⟨[],rfl,by simp [walk],True.intro⟩
 | succ n ih=>
   let c:=test (p++[false])
   obtain ⟨r,hl,he,ha⟩:=ih (p++[c])
   refine ⟨c::r,by simp [hl],?_,⟨rfl,ha⟩⟩
   simpa [walk,c,List.append_assoc] using he

theorem walk_along (test:Word→Bool)(target:Word)
 (h:walk test target.length []=target):along test [] target:=by
 obtain ⟨r,_,hr,ha⟩:=walk_path test target.length []
 have he:r=target:=by simpa using hr.symm.trans h
 simpa [he] using ha

-- Every 1 actually chosen by the checked greedy walk certifies that
-- the corresponding 0 alternative has no satisfying completion.
theorem chosenOne_excludesEarlier (f:CNF)(oracle:Word→Option Word)
 (target pre post:Word)(he:target=pre++true::post)
 (hw:walk (refuted f oracle) target.length []=target):
 ¬∃u,prefixAgrees (pre++[false]) u∧sat f u:=by
 have ha:=walk_along _ _ hw
 rw [he,along_append] at ha
 have hb:refuted f oracle (pre++[false])=true:=by
   have hh:=ha.2
   simpa [along] using hh.1
 rintro ⟨u,hm,hs⟩
 rw [no_false_prefix_refutation f oracle _ u hm hs] at hb
 contradiction

#print axioms along_append
#print axioms walk_path
#print axioms walk_along
#print axioms chosenOne_excludesEarlier
end ATG.R3485
