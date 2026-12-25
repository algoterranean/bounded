import PaperISparseCutSuccess1074
import PaperISparseContradiction1074

/-! Arbitrarily supplied canonical-cut sparse histories have their genuine
metadata and exact terminal states fixed coordinatewise. This is not an
existence assertion or an assumption about nonstandard computations:
bounded Łoś and the previously verified native chronology guarantee
uniqueness on a large set of actual standard coordinates. -/
namespace PaperI.SparseCutUniqueness1075
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof
open PaperI.SparseRecord1074 PaperI.SparseSyntax1074 PaperI.SparseClosure1074
open PaperI.SparseCut1074 PaperI.SparseCutSuccess1074 PaperI.SparsePair1073
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.CanonicalStrings
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.PaperII.Loader
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem record_coordinates (q b n t:canonicalCut.Num)(E Z F:canonicalCut.Str)
    (h:ValidRecord canonicalCut q b n t E Z F):
    ∀ᶠ i in (U:Filter Nat), nr q i=effectiveQ (sr E i) ∧ nr b i=width (nr q i) ∧
      ∃ f:Bits,sr F i=mark f∧f.length=nr n i:=
  ((record_los q b n t E Z F record).mp h).mono fun i hi=>metadata _ _ _ _ _ _ _ hi

theorem marked_coordinates (q b n t:canonicalCut.Num)(E Z F:canonicalCut.Str)
    (h:ValidRecord canonicalCut q b n t E Z F):
    ∀ᶠ i in (U:Filter Nat),(sr F i).length=nr n i+1∧rawBit (nr n i) (sr F i):=by
  exact (record_coordinates q b n t E Z F h).mono fun i hi=>by
    obtain ⟨f,hf,hlen⟩:=hi.2.2
    rw [hf,←hlen]
    simp [mark,rawBit,List.getElem?_append_right]

theorem cut_record_guard (q b n t:canonicalCut.Num)(E Z F:canonicalCut.Str)
    (h:ValidRecord canonicalCut q b n t E Z F):Guard canonicalCut F:=by
  have hh:=marked_coordinates q b n t E Z F h
  have hl:(canonicalCut.length F).val=(canonicalCut.add n canonicalCut.one).val:=by
    change Len F.val=addM n.val (standard 1)
    rw [←sr_exact F,←nr_exact n]
    change ofSeq (fun i=>(sr F i).length)=addM (ofSeq (nr n)) (ofSeq (fun _=>1))
    rw [addM_seq]
    exact (seq_eq _ _).mpr (hh.mono fun i hi=>hi.1)
  have hle:canonicalCut.le n (canonicalCut.length F):=by
    change leM n.val (Len F.val)
    rw [←nr_exact n,←sr_exact F]
    change leM (ofSeq (nr n)) (ofSeq (fun i=>(sr F i).length))
    exact (leM_seq _ _).mpr (hh.mono fun i hi=>by omega)
  have hb:canonicalCut.bit n F:=by
    change Bit n.val F.val
    rw [←nr_exact n,←sr_exact F]
    exact hh.mono fun i hi=>hi.2
  exact ⟨n,hle,Subtype.ext hl,hb⟩

theorem cut_length_unique (q b n t q' b' n' t':canonicalCut.Num)(E Z E' Z' F:canonicalCut.Str)
    (h:ValidRecord canonicalCut q b n t E Z F)
    (h':ValidRecord canonicalCut q' b' n' t' E' Z' F):n=n':=by
  have hh:=(marked_coordinates q b n t E Z F h).and (marked_coordinates q' b' n' t' E' Z' F h')
  apply Subtype.ext
  rw [←nr_exact n,←nr_exact n']
  exact (seq_eq _ _).mpr (hh.mono fun i hi=>by omega)

theorem cut_flag_unique (q b n q' b' n' t:canonicalCut.Num)(E Z Z' F:canonicalCut.Str)
    (h:ValidRecord canonicalCut q b n t E Z F)
    (h':ValidRecord canonicalCut q' b' n' t E Z' F)(v:Bool):
    Verdict canonicalCut q b n t E Z F v↔Verdict canonicalCut q' b' n' t E Z' F v:=by
  have h1:=(record_los q b n t E Z F record).mp h
  have h2:=(record_los q' b' n' t E Z' F record).mp h'
  unfold Verdict
  rw [record_los,record_los]
  apply Filter.eventually_congr
  exact (h1.and h2).mono fun i hi=>by
    obtain ⟨hq,_,f,hf,hn⟩:=metadata _ _ _ _ _ _ _ hi.1
    obtain ⟨hq',_,f',hf',hn'⟩:=metadata _ _ _ _ _ _ _ hi.2
    have heq:nr q i=nr q' i:=hq.trans hq'.symm
    have hnF:(sr F i).length=nr n i+1:=by rw [hf];simp [mark,hn]
    have hnF':(sr F i).length=nr n' i+1:=by rw [hf'];simp [mark,hn']
    have hne:nr n i=nr n' i:=by omega
    rw [exact_record_flag _ _ _ _ _ _ _ hi.1 v,exact_record_flag _ _ _ _ _ _ _ hi.2 v,heq,hne]

theorem cut_incompatible (s a:Nat)(E F R:canonicalCut.Str)(c:canonicalCut.Num):
    Failure canonicalCut s a E F R c→¬Success canonicalCut s a E F R c:=by
  rintro ⟨q,b,r,w,n,Z,W,hZ,hW,hR,hfail⟩
    ⟨q',b',r',w',n',Z',W',hZ',hW',hR',hterm,hagree⟩
  have hne:n=n':=cut_length_unique q b n _ q' b' n' _ E Z E Z' F hZ hZ'
  subst n'
  have cand_eq(v:Bool):Verdict canonicalCut q b n (clk canonicalCut n c s) E Z F v↔
      Verdict canonicalCut q' b' n (clk canonicalCut n c s) E Z' F v:=
    cut_flag_unique _ _ _ _ _ _ _ _ _ _ _ hZ hZ' v
  have ref_eq(v:Bool):Verdict canonicalCut r w n (rclk canonicalCut n a) R W F v↔
      Verdict canonicalCut r' w' n (rclk canonicalCut n a) R W' F v:=
    cut_flag_unique _ _ _ _ _ _ _ _ _ _ _ hW hW' v
  unfold SparseSyntax1074.Term at hfail hterm
  exact hfail.elim (fun h=>h (hterm.imp (cand_eq true).mpr (cand_eq false).mpr))
    (fun h=>h ((cand_eq true).trans (hagree.trans (ref_eq true).symm)))

theorem cut_H_false (s a:Nat)(R:Code)(href:Reference s R a)(hs:1≤s)
    (ν:NEnv canonicalCut)(σ:SEnv canonicalCut):
    ¬Holds canonicalCut ν σ (H s a (markedCode .search R)):=by
  intro h
  obtain ⟨ref,hR,hfail⟩:=(H_sem _ _ _ _ _ _).mp h
  obtain ⟨ref',hR',E,c,hc,hsuccess⟩:=(T_sem _ _ _ _ _ _).mp (cut_T s a R href hs ν σ)
  have he:ref=ref':=Subtype.ext (((cut_lit _ _).mp hR).trans ((cut_lit _ _).mp hR').symm)
  subst ref'
  obtain ⟨F,hF⟩:=hfail E c hc
  have hG:Guard canonicalCut F:=by
    obtain ⟨q,b,r,w,n,Z,W,hZ,hW,hR,hfail⟩:=hF
    exact cut_record_guard _ _ _ _ _ _ _ hZ
  exact cut_incompatible s a E F ref c hF (hsuccess F hG)

#print axioms record_coordinates
#print axioms marked_coordinates
#print axioms cut_record_guard
#print axioms cut_length_unique
#print axioms cut_flag_unique
#print axioms cut_incompatible
#print axioms cut_H_false
end
end PaperI.SparseCutUniqueness1075
