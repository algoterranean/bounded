import PaperISparseStandard1074

namespace PaperI.SparseContradiction1074
open PaperI.Native PaperI.NativeFormula PaperI.SparseSyntax1074 PaperI.SparseClosure1074
open PaperI.SparseStandard1074 PaperI.SparseRecord1074 PaperI.SparsePair1073
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open ATG.PaperII.Loader
noncomputable section
set_option maxHeartbeats 1000000

theorem standard_incompatible (s a:Nat)(E F R:stdCanonical.Str)(c:stdCanonical.Num):
    Failure stdCanonical s a E F R c→¬Success stdCanonical s a E F R c :=by
  rintro ⟨q,b,r,w,n,Z,W,hZ,hW,hR,hfail⟩ ⟨q',b',r',w',n',Z',W',hZ',hW',hR',hterm,hagree⟩
  simp only [std_clk,std_rclk] at hZ hW hR hfail
  simp only [std_clk,std_rclk] at hZ' hW' hR' hterm hagree
  have hZ0:=(std_record _ _ _ _ _ _ _).mp hZ
  have hW0:=(std_record _ _ _ _ _ _ _).mp hW
  have hZ1:=(std_record _ _ _ _ _ _ _).mp hZ'
  have hW1:=(std_record _ _ _ _ _ _ _).mp hW'
  obtain ⟨hq,hb,f,hf,hn⟩:=metadata _ _ _ _ _ _ _ hZ0
  obtain ⟨hq',hb',f',hf',hn'⟩:=metadata _ _ _ _ _ _ _ hZ1
  obtain ⟨hr,hw,_⟩:=metadata _ _ _ _ _ _ _ hW0
  obtain ⟨hr',hw',_⟩:=metadata _ _ _ _ _ _ _ hW1
  have hnF:F.val.length=Nat.add n 1:=by rw [hf];simp [mark,hn]
  have hnF':F.val.length=Nat.add n' 1:=by rw [hf'];simp [mark,hn']
  have hlen:n=n':=Nat.add_right_cancel (hnF.symm.trans hnF')
  have hqeq:q=q':=hq.trans hq'.symm
  have hbeq:b=b':=by rw [hb,hb',hqeq]
  have hreq:r=r':=hr.trans hr'.symm
  have hweq:w=w':=by rw [hw,hw',hreq]
  rw [←hqeq,←hbeq,←hlen] at hZ' hZ1 hterm hagree
  rw [←hreq,←hweq,←hlen] at hW' hW1 hR'
  rw [←hreq,←hweq] at hagree
  have cand_eq (v:Bool):
      Verdict stdCanonical q b n (Nat.mul c (Nat.pow (Nat.add n 2) s)) E Z F v↔Verdict stdCanonical q b n (Nat.mul c (Nat.pow (Nat.add n 2) s)) E Z' F v :=
    (std_flag _ _ _ _ _ _ _ _).trans ((exact_record_flag _ _ _ _ _ _ _ hZ0 v).trans
      ((exact_record_flag _ _ _ _ _ _ _ hZ1 v).symm.trans (std_flag _ _ _ _ _ _ _ _).symm))
  have ref_eq (v:Bool):
      Verdict stdCanonical r w n (Nat.pow (Nat.add n 2) a) R W F v↔Verdict stdCanonical r w n (Nat.pow (Nat.add n 2) a) R W' F v :=
    (std_flag _ _ _ _ _ _ _ _).trans ((exact_record_flag _ _ _ _ _ _ _ hW0 v).trans
      ((exact_record_flag _ _ _ _ _ _ _ hW1 v).symm.trans (std_flag _ _ _ _ _ _ _ _).symm))
  unfold SparseSyntax1074.Term at hfail hterm
  exact hfail.elim (fun h=>h (hterm.imp (cand_eq true).mpr (cand_eq false).mpr))
    (fun h=>h ((cand_eq true).trans (hagree.trans (ref_eq true).symm)))

theorem standard_T_false (s a:Nat)(R:Code)(href:Reference s R a)(ν:NEnv stdCanonical)(σ:SEnv stdCanonical):
    ¬Holds stdCanonical ν σ (T s a (markedCode .search R)):=by
  intro ht
  obtain ⟨ref,hR,E,c,hc,hS⟩:=(T_sem _ _ _ _ _ _).mp ht
  obtain ⟨F,hF⟩:=standard_failure s a R href E c (Nat.pos_of_ne_zero hc)
  let ref0:stdCanonical.Str:=⟨markedCode .search R,Or.inr (by unfold markedCode mark;rw [List.getLast?_append];rfl)⟩
  have he:ref=ref0:=Subtype.ext ((std_lit _ _).mp hR)
  have hG:Guard stdCanonical F:=by
    obtain ⟨q,b,r,w,n,Z,W,hZ,_,_,_⟩:=hF
    rw [std_clk] at hZ
    obtain ⟨_,_,f,hf,_⟩:=metadata _ _ _ _ _ _ _ ((std_record _ _ _ _ _ _ _).mp hZ)
    have hE:F=(⟨mark f,Or.inr (by simp [mark])⟩:stdCanonical.Str):=Subtype.ext hf
    rw [hE]
    exact std_guard_mark f
  exact standard_incompatible _ _ E F ref0 c hF (he ▸ hS F hG)

#print axioms standard_incompatible
#print axioms standard_T_false
end
end PaperI.SparseContradiction1074
