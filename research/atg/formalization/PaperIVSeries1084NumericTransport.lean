import PaperIVSeries1084GeneratedNumeric
import PaperIVSeries1084Header
import PaperIVSeries1084Eval

namespace ATG.PaperIVSeries1084
open ATG.PaperIVSeries1079 ATG.PaperIVSeries1082 ATG.PaperIVSeries1083 ATG.PaperIVSeries1083.Gate
set_option maxHeartbeats 4000000

theorem pow_numeric_congr (H T i : Nat) (F G : Nat→Nat) (hi:i<T)
    (ha:∀ r<8+T*(15+12*H), G r=F r) (hH:0<H) (outer:Bool)
    (hp:PowNumeric H F i outer) : PowNumeric H G i outer :=by
  have hs (p:Nat)(hp:p<15):G (stageAddr H i p)=F (stageAddr H i p):=
    ha _ (stage_addr_small _ _ _ _ hi (by omega))
  have hf (j p:Nat)(hj:j<H)(hp:p<6):G (powerAddr H i j outer p)=F (powerAddr H i j outer p):=
    ha _ (pow_addr_small _ _ _ _ _ _ hi hj hp)
  obtain ⟨h0,h3,hr⟩:=hp
  refine ⟨?_,?_,?_⟩
  · dsimp only at h0 ⊢
    rw [hf 0 0 hH (by decide),hs _ (by cases outer <;> decide)]
    exact h0
  · dsimp only at h3 ⊢
    rw [hf 0 3 hH (by decide),hs _ (by cases outer <;> decide)]
    exact h3
  · intro j hj
    obtain ⟨hz,hn⟩:=hr j hj
    dsimp only at hz hn ⊢
    rw [hf j 0 hj (by decide),hf j 1 hj (by decide),hf j 2 hj (by decide),hf j 3 hj (by decide),
        hf j 4 hj (by decide),hf j 5 hj (by decide),hs 4 (by decide)]
    refine ⟨hz,?_⟩
    intro hne
    obtain ⟨hj',h1,h2,h3,h4,h5,h6,h7⟩:=hn hne
    rw [hf (j+1) 0 hj' (by decide),hf (j+1) 3 hj' (by decide)]
    exact ⟨hj',h1,h2,h3,h4,h5,h6,h7⟩

theorem stage_numeric_congr (H T i : Nat) (F G : Nat→Nat) (hi:i<T)
    (ha:∀ r<8+T*(15+12*H), G r=F r) (hH:0<H)
    (hp:StageNumeric T H F i) : StageNumeric T H G i :=by
  have hglobal (p:Nat)(hp:p<8):G p=F p:=ha _ (by omega)
  have hs (p:Nat)(hp:p<15):G (stageAddr H i p)=F (stageAddr H i p):=
    ha _ (stage_addr_small _ _ _ _ hi (by omega))
  obtain ⟨hm,hc,h10,hq,hpi,hpo,hstep,hterm⟩:=hp
  unfold StageNumeric
  dsimp only at hm hc h10 hq hstep hterm ⊢
  rw [hs 5 (by decide),hs 4 (by decide),hs 1 (by decide),hglobal 2 (by decide),
      hs 3 (by decide),hs 6 (by decide),hs 7 (by decide),hs 8 (by decide),
      hs 0 (by decide),hs 9 (by decide),hs 10 (by decide),hs 11 (by decide),
      hs 12 (by decide),hs 13 (by decide),hs 14 (by decide),
      hglobal 0 (by decide),hglobal 1 (by decide),hglobal 7 (by decide)]
  refine ⟨hm,hc,h10,hq,pow_numeric_congr H T i F G hi ha hH false hpi,
    pow_numeric_congr H T i F G hi ha hH true hpo,?_,hterm⟩
  intro hj
  rw [ha _ (stage_addr_small H T (i+1) 0 hj (by omega)),
      ha _ (stage_addr_small H T (i+1) 1 hj (by omega))]
  exact hstep hj

theorem actual_reference_packed_numeric (l n:Nat)(hn:n<2^l) :
    ReferenceNumeric n (checkerWitness n).length (refH l) (checkerBit n)
      (val (refK l) (packedReference l n)) :=by
  let G:=val (refK l) (packedReference l n)
  let H:=refH l
  let t:=(checkerWitness n).length
  have ha : ∀ r<8+t*(15+12*H),G r=F l n r :=by
    intro r hr
    exact gate_primary_value l n r hn hr
  obtain ⟨ht,hH,h0,h1,h2,hb,hp,hq,hstage⟩:=actual_reference_numeric l n hn
  change ReferenceNumeric n t H (checkerBit n) G
  refine ⟨ht,hH,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ha 0 (by omega),h0]
  · rw [ha 1 (by omega),ha 0 (by omega),h1]
  · rw [ha 2 (by omega),ha 1 (by omega),h2]
  · rw [ha 7 (by omega),hb]
  · rw [ha _ (stage_addr_small H t 0 0 ht (by omega)),hp]
  · rw [ha _ (stage_addr_small H t 0 1 ht (by omega)),hq]
  · intro i hi
    exact stage_numeric_congr H t i (F l n) G hi ha hH (hstage i hi)

#print axioms pow_numeric_congr
#print axioms stage_numeric_congr
#print axioms actual_reference_packed_numeric
end ATG.PaperIVSeries1084
