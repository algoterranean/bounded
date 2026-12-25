import PaperIVSeries1083ReferenceInput

namespace ATG.PaperIVSeries1083
open ATG.PaperIVSeries1077 ATG.PaperIVSeries1078 ATG.PaperIVSeries1079 ATG.PaperIVSeries1082
set_option maxHeartbeats 2000000

def stageAddr (H i j : Nat) := 8+i*(15+12*H)+j
def powerAddr (H i j : Nat) (outer : Bool) (f : Nat) :=
  stageAddr H i 15+(if outer then 6*H else 0)+6*j+f
def getStage (H : Nat) (F : Nat→Nat) (i : Nat) : Row :=
  ⟨F (stageAddr H i 0),F (stageAddr H i 1),F (stageAddr H i 2),F (stageAddr H i 3)⟩
def getPower (H : Nat) (F : Nat→Nat) (outer : Bool) (i j : Nat) : PowRow :=
  ⟨F (powerAddr H i j outer 0),F (powerAddr H i j outer 1),
    F (powerAddr H i j outer 2),F (powerAddr H i j outer 3)⟩

def clipNumeric (cap raw dst : Nat) : Prop :=
  (raw<cap ∧ dst=raw)∨(¬raw<cap ∧ dst=cap)

theorem clip_numeric_exact (cap raw dst : Nat) (h:clipNumeric cap raw dst) :
    dst=min cap raw := by
  rcases h with ⟨h,he⟩|⟨h,he⟩
  · rw [he,min_eq_right (by omega)]
  · rw [he,min_eq_left (by omega)]

/-- Numeric semantic relations after decoding every actual fixed-width
field and checking each arithmetic gate. They correspond exactly to
the intended topology of the literal stage/power checker. -/
def PowNumeric (H : Nat) (F : Nat→Nat) (i : Nat) (outer : Bool) : Prop :=
  let f:=fun j p=>F (powerAddr H i j outer p)
  let s:=fun p=>F (stageAddr H i p)
  f 0 0=s (if outer then 2 else 1) ∧ f 0 3=s (if outer then 3 else 2) ∧
  ∀ j<H,
    (f j 0=0 → f j 1=0 ∧ f j 2=0 ∧ f j 3=1) ∧
    (f j 0≠0 → j+1<H ∧ f (j+1) 0=f j 0/2 ∧ f j 1=f (j+1) 3 ∧
      f j 4=f j 1*f j 1 ∧ clipNumeric (s 4) (f j 4) (f j 2) ∧
      f j 5=f j 2*10 ∧
      (f j 0%2=0→f j 3=f j 2) ∧
      (f j 0%2≠0→clipNumeric (s 4) (f j 5) (f j 3)))

def StageNumeric (t H : Nat) (F : Nat→Nat) (i : Nat) : Prop :=
  let s:=fun p=>F (stageAddr H i p)
  s 5=F 2*s 1 ∧ s 4=s 5+1 ∧ 10≤s 4 ∧ 0<s 1 ∧
  PowNumeric H F i false ∧ PowNumeric H F i true ∧
  (i+1<t → s 3<s 4 ∧ s 6=s 3/s 1 ∧ s 7=s 3%s 1 ∧ s 7=0 ∧
    s 8=s 0*s 6 ∧ F (stageAddr H (i+1) 0)=s 8+1 ∧ F (stageAddr H (i+1) 1)=s 3) ∧
  (i+1=t → s 3=s 4 ∧ s 9=F 0*s 0 ∧ s 10=F 1*s 0 ∧
    s 11=s 9/s 1 ∧ s 13=s 9%s 1 ∧ s 12=s 10/s 1 ∧ s 14=s 10%s 1 ∧
    s 12=s 11+F 7)

def ReferenceNumeric (n t H b : Nat) (F : Nat→Nat) : Prop :=
  0<t ∧ 0<H ∧ F 0=n ∧ F 1=F 0+1 ∧ F 2=F 1+F 1 ∧ F 7=b ∧
  F (stageAddr H 0 0)=1 ∧ F (stageAddr H 0 1)=10 ∧
  ∀ i<t,StageNumeric t H F i

theorem pow_numeric_sound (H : Nat) (F : Nat→Nat) (i : Nat) (outer : Bool)
    (hH:0<H) (hc:10≤F (stageAddr H i 4))
    (h:PowNumeric H F i outer) :
    PowGrid (F (stageAddr H i 4)) 10
      (F (stageAddr H i (if outer then 2 else 1))) (F (stageAddr H i (if outer then 3 else 2)))
      H (getPower H F outer i) := by
  obtain ⟨he,hv,hr⟩:=h
  dsimp only at he hv hr
  refine ⟨hH,he,hv,?_⟩
  intro j hj
  obtain ⟨hzero,hpos⟩:=hr j hj
  simp only [getPower]
  by_cases hz:F (powerAddr H i j outer 0)=0
  · rw [if_pos hz,min_eq_right (by omega : 1≤F (stageAddr H i 4))]
    exact hzero hz
  · rw [if_neg hz]
    obtain ⟨hj',he',hc',hp,hs,hp',hev,hod⟩:=hpos hz
    have hs':=clip_numeric_exact _ _ _ hs
    try dsimp only at hs'
    refine ⟨hj',he',hc',?_,?_⟩
    · change F (powerAddr H i j outer 2)=_
      rw [hs',hp];rfl
    · change F (powerAddr H i j outer 3)=_
      rw [min_eq_right hc]
      by_cases hEven:F (powerAddr H i j outer 0)%2=0
      · rw [if_pos hEven];exact hev hEven
      · rw [if_neg hEven]
        exact (clip_numeric_exact _ _ _ (hod hEven)).trans (by rw [hp'];rfl)

theorem numeric_reference_sound (n t H b : Nat) (F : Nat→Nat)
    (h:ReferenceNumeric n t H b F) : b=checkerBit n := by
  obtain ⟨ht,hH,hn,hn1,hn2,hb,hp,hq,hs⟩:=h
  apply referenceGrid_sound n t H b (getStage H F) (getPower H F false) (getPower H F true)
  refine ⟨ht,hp,hq,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hm,hc,h10,hq,hi',ho',hstep,hterm⟩:=hs i hi
    dsimp only at hm hc h10 hq hstep hterm
    have hcap : F (stageAddr H i 4)=cap n (getStage H F i).q := by
      simp only [cap,getStage]
      rw [hc,hm,hn2,hn1,hn];ring
    unfold StageGrid
    rw [←hcap]
    exact ⟨pow_numeric_sound H F i false hH h10 hi',pow_numeric_sound H F i true hH h10 ho'⟩
  · intro i hi hij
    obtain ⟨hm,hc,h10,hq,hi',ho',hstep,hterm⟩:=hs i hi
    dsimp only at hm hc h10 hq hstep hterm
    obtain ⟨hfailed,hratio,hrem,hzero,hprod,hnextP,hnextQ⟩:=hstep hij
    try dsimp only at hfailed hratio hrem hzero hprod hnextP hnextQ
    have hcap : F (stageAddr H i 4)=cap n (getStage H F i).q := by
      simp only [cap,getStage]
      rw [hc,hm,hn2,hn1,hn];ring
    refine ⟨?_,?_,hnextQ⟩
    · unfold passed
      rw [←hcap]
      change (F (stageAddr H i 3)==F (stageAddr H i 4))=false
      simp [show F (stageAddr H i 3)≠F (stageAddr H i 4) by omega]
    · unfold nextP getStage
      rw [hnextP,hprod,hratio]
  · intro i hi hij
    obtain ⟨hm,hc,h10,hq,hi',ho',hstep,hterm⟩:=hs i hi
    dsimp only at hm hc h10 hq hstep hterm
    obtain ⟨hpass,hp0,hp1,hq0,hr0,hq1,hr1,hout⟩:=hterm hij
    try dsimp only at hpass hp0 hp1 hq0 hr0 hq1 hr1 hout
    have hcap : F (stageAddr H i 4)=cap n (getStage H F i).q := by
      simp only [cap,getStage]
      rw [hc,hm,hn2,hn1,hn];ring
    constructor
    · unfold passed
      rw [←hcap]
      change (F (stageAddr H i 3)==F (stageAddr H i 4))=true
      simp [hpass]
    · unfold ratWord getStage
      rw [←hn,←hn1,←hp0,←hp1,←hq0,←hq1,hout,hb]
      omega

end ATG.PaperIVSeries1083
