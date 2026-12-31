import ClockLaws3518
import BaseSyntax3502
namespace G3510
open G3446 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof
noncomputable section
set_option maxHeartbeats 3000000

def capStart:Term 3:=substTerm ![z,.var 0,.var 1,.var 2] cap4
def capNext:Term 4:=substTerm ![add (.var 0) one,.var 1,.var 2,.var 3] cap4

theorem capStart_value (P:Structure)(B T D:P.Carrier):
    value P capStart ![B,T,D]=capP P (smallZero P) B T D:=by
  unfold capStart capP;rw [value_subst]
  congr 1;funext k;fin_cases k
  · exact value_zero _ _
  · rfl
  · rfl
  · rfl

theorem capNext_value (P:Structure)(i B T D:P.Carrier):
    value P capNext ![i,B,T,D]=capP P (plus P i (smallOne P)) B T D:=by
  unfold capNext capP;rw [value_subst]
  congr 1;funext k;fin_cases k
  · change value P (add (.var 0) one) ![i,B,T,D]=plus P i (smallOne P)
    rw [value_add,value_one];rfl
  · rfl
  · rfl
  · rfl

def startLaw:OpenFormula 3:=.eq capStart one
def boundLaw:OpenFormula 4:=
  .imp (.and (.le one (len (.var 2))) (.le (.var 0) (len (.var 3))))
    (.le cap4 (len (.var 2)))
def product4:Term 4:=mul (len (.var 1)) cap4
def stepLaw:OpenFormula 4:=
  .imp (.and (.le (.var 0) (len (.var 3))) (.not (.eq (.var 0) (len (.var 3)))))
    (.or (.and (.le product4 (len (.var 2))) (.eq capNext product4))
      (.and (.le (len (.var 2)) product4) (.eq capNext (len (.var 2)))))

theorem start_sem (P:Structure)(B T D:P.Carrier):
    Holds P ![B,T,D] (embedOpen startLaw)↔capP P (smallZero P) B T D=smallOne P:=by
  change value P capStart ![B,T,D]=value P one ![B,T,D]↔_
  rw [capStart_value,value_one]
theorem bound_sem (P:Structure)(i B T D:P.Carrier):
    Holds P ![i,B,T,D] (embedOpen boundLaw)↔
      (P.le (smallOne P) (L P T)∧P.le i (L P D)→P.le (capP P i B T D) (L P T)):=by
  change ((P.le (value P one ![i,B,T,D]) (L P T)∧P.le i (L P D))→P.le (capP P i B T D) (L P T))↔_
  rw [value_one]
theorem step_sem (P:Structure)(i B T D:P.Carrier):
    Holds P ![i,B,T,D] (embedOpen stepLaw)↔
      (P.le i (L P D)∧i≠L P D→
        (P.le (times P (L P B) (capP P i B T D)) (L P T)∧
          capP P (plus P i (smallOne P)) B T D=times P (L P B) (capP P i B T D))∨
        (P.le (L P T) (times P (L P B) (capP P i B T D))∧
          capP P (plus P i (smallOne P)) B T D=L P T)):=by
  change (P.le i (L P D)∧i≠L P D→
    (P.le (value P product4 ![i,B,T,D]) (L P T)∧value P capNext ![i,B,T,D]=value P product4 ![i,B,T,D])∨
    (P.le (L P T) (value P product4 ![i,B,T,D])∧value P capNext ![i,B,T,D]=L P T))↔_
  simp only [capNext_value,product4,value_mul,value_len,capP]
  rfl

theorem cap_standard (i B T D:Nat):
    capP standardStructure i B T D=PaperI.capped B.size T.size (min i D.size):=by
  unfold capP
  rw [standard_value,cap4,capAt_exact]
  rfl

theorem start_standard (x:Args 3):standardEval x startLaw:=by
  rw [←standard_open,args3_eta x,start_sem]
  change capP standardStructure (0:Nat) (x 0) (x 1) (x 2)=(1:Nat)
  rw [cap_standard,Nat.zero_min];rfl

theorem bound_standard (x:Args 4):standardEval x boundLaw:=by
  rw [←standard_open,args4_eta x,bound_sem]
  rintro ⟨ht,hi⟩
  change 1≤(x 2).size at ht
  change x 0≤(x 3).size at hi
  change Nat.le (capP standardStructure (x 0) (x 1) (x 2) (x 3)) (x 2).size
  rw [cap_standard,Nat.min_eq_left hi]
  cases h:x 0 with
  | zero=>exact ht
  | succ i=>exact Nat.min_le_left _ _

theorem step_standard (x:Args 4):standardEval x stepLaw:=by
  rw [←standard_open,args4_eta x,step_sem]
  rintro ⟨hi,hn⟩
  change x 0≤(x 3).size at hi
  change x 0≠(x 3).size at hn
  change (Nat.le (Nat.mul (x 1).size (capP standardStructure (x 0) (x 1) (x 2) (x 3))) (x 2).size∧
    (capP standardStructure (x 0+1) (x 1) (x 2) (x 3))=Nat.mul (x 1).size (capP standardStructure (x 0) (x 1) (x 2) (x 3)))∨
    (Nat.le (x 2).size (Nat.mul (x 1).size (capP standardStructure (x 0) (x 1) (x 2) (x 3)))∧
    (capP standardStructure (x 0+1) (x 1) (x 2) (x 3))=(x 2).size)
  simp only [cap_standard,Nat.min_eq_left hi,Nat.min_eq_left (show x 0+1≤(x 3).size from by omega),PaperI.capped]
  by_cases h:(x 1).size*PaperI.capped (x 1).size (x 2).size (x 0)≤(x 2).size
  · exact Or.inl ⟨h,Nat.min_eq_right h⟩
  · have h':(x 2).size≤(x 1).size*PaperI.capped (x 1).size (x 2).size (x 0):=by omega
    exact Or.inr ⟨h',Nat.min_eq_left h'⟩

theorem start_model {P:Structure}(HU:UOpen P)(B T D:P.Carrier):
    capP P (smallZero P) B T D=smallOne P:=
  (start_sem P B T D).mp (HU startLaw start_standard ![B,T,D])

theorem bound_model {P:Structure}(HU:UOpen P)(i B T D:P.Carrier)
    (ht:P.le (smallOne P) (L P T))(hi:P.le i (L P D)):
    P.le (capP P i B T D) (L P T):=
  (bound_sem P i B T D).mp (HU boundLaw bound_standard ![i,B,T,D]) ⟨ht,hi⟩

theorem step_model {P:Structure}(HU:UOpen P)(i B T D:P.Carrier)
    (hi:P.le i (L P D))(hn:i≠L P D):
    (P.le (times P (L P B) (capP P i B T D)) (L P T)∧
          capP P (plus P i (smallOne P)) B T D=times P (L P B) (capP P i B T D))∨
        (P.le (L P T) (times P (L P B) (capP P i B T D))∧
          capP P (plus P i (smallOne P)) B T D=L P T):=
  (step_sem P i B T D).mp (HU stepLaw step_standard ![i,B,T,D]) ⟨hi,hn⟩

#print axioms capStart_value
#print axioms capNext_value
#print axioms cap_standard
#print axioms start_model
#print axioms bound_model
#print axioms step_model
end
end G3510
namespace G3510
open G3446 G3494 G3502
open ATG.TwoSorted
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms
open ATGPaperIIIV0Arith
noncomputable section
set_option maxHeartbeats 4000000

theorem UOpen_zero_le {P:Structure}(HU:UOpen P)(a:P.Carrier):P.le (smallZero P) a:=by
  have h:=HU (n:=1) (.le z (.var 0)) (fun x=>by change 0≤x 0;omega) ![a]
  change P.le (value P z ![a]) a at h
  rwa [value_zero] at h

theorem UOpen_successor_le {P:Structure}(HU:UOpen P)(i d:P.Carrier)
    (h:P.le i d)(hne:i≠d):P.le (plus P i (smallOne P)) d:=by
  have hh:=HU (n:=2) (.imp (.and (.le (.var 0) (.var 1)) (.not (.eq (.var 0) (.var 1))))
    (.le (add (.var 0) one) (.var 1))) (fun x=>by
      change x 0≤x 1∧x 0≠x 1→x 0+1≤x 1;omega) ![i,d] ⟨h,hne⟩
  change P.le (value P (add (.var 0) one) ![i,d]) d at hh
  rw [value_add,value_one] at hh;exact hh

-- Actual physical prefix code output in the canonical length model
-- of EVERY true-open structure. No V0 comprehension or induction assumed.
theorem true_open_prefix_total {P:Structure}(HU:UOpen P)(H:SmallFacts P)
    (b t d:(lenModel P H).Num)(ht:(lenModel P H).le (lenModel P H).one t):
    ∃W:(lenModel P H).Str,PrefixClock (lenModel P H) b t d W:=by
  let M:=lenModel P H
  obtain ⟨B,hB⟩:=b.property
  obtain ⟨T,hT⟩:=t.property
  obtain ⟨D,hD⟩:=d.property
  let W:=outP P B T D
  have hshape:=shape_model HU B T D
  have hlen:M.length W=suc M (carea M t d):=by
    apply Subtype.ext
    change L P W=plus P (areaP P t.val d.val) (smallOne P)
    rw [←hT,←hD];exact hshape.1
  have hm:M.bit (carea M t d) W:=by
    change onP P W (areaP P t.val d.val)
    rw [←hT,←hD];exact hshape.2
  have ht':P.le (smallOne P) (L P T):=by rw [hT];exact ht
  have hrow(i j:M.Num)(hi:M.le i d)(hj:M.le j t):
      CBit M t W i j↔j.val=capP P i.val B T D:=by
    change onP P W (addrP P t.val i.val j.val)↔_
    rw [←hT]
    exact row_model HU i.val j.val B T D (hD.symm ▸ hi) (hT.symm ▸ hj)
  have hstart:CBit M t W M.zero M.one:=by
    apply (hrow M.zero M.one (UOpen_zero_le HU d.val) ht).mpr
    exact (start_model HU B T D).symm
  refine ⟨W,hlen,hm,ht,hstart,?_,?_⟩
  · intro i hi
    have hbound:P.le (capP P i.val B T D) t.val:=hT ▸ bound_model HU i.val B T D ht' (hD.symm ▸ hi)
    let r:M.Num:=⟨capP P i.val B T D,H.down _ _ hbound t.property⟩
    refine ⟨r,hbound,?_⟩
    intro j hj
    exact (hrow i j hi hj).trans ⟨fun h=>Subtype.ext h,fun h=>congrArg Subtype.val h⟩
  · intro i hi hlt u hu v hv hbu hbv
    have hn:i.val≠d.val:=fun h=>hlt.2 (Subtype.ext h)
    have hnext:M.le (suc M i) d:=UOpen_successor_le HU _ _ hi hn
    have eu:u.val=capP P i.val B T D:=(hrow i u hi hu).mp hbu
    have ev:v.val=capP P (plus P i.val (smallOne P)) B T D:=(hrow (suc M i) v hnext hv).mp hbv
    have hr:=step_model HU i.val B T D (hD.symm ▸ hi) (fun h=>hn (h.trans hD))
    rw [←eu,←ev,hB,hT] at hr
    rcases hr with ⟨hle,he⟩|⟨hle,he⟩
    · exact Or.inl ⟨hle,Subtype.ext he⟩
    · exact Or.inr ⟨hle,Subtype.ext he⟩

-- All true-open models have a prefix, independent of a chosen
-- SmallFacts witness; this version needs only the true open schema.
theorem canonical_prefix_total {P:Structure}(HU:UOpen P)
    (b t d:(lenModel P (UOpen_smallFacts HU)).Num)
    (ht:(lenModel P (UOpen_smallFacts HU)).le (lenModel P (UOpen_smallFacts HU)).one t):
    ∃W:(lenModel P (UOpen_smallFacts HU)).Str,PrefixClock (lenModel P (UOpen_smallFacts HU)) b t d W:=
  true_open_prefix_total HU (UOpen_smallFacts HU) b t d ht

#print axioms UOpen_zero_le
#print axioms UOpen_successor_le
#print axioms true_open_prefix_total
#print axioms canonical_prefix_total
end
end G3510
