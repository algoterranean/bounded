import CrossTimeProof3631
namespace G3510
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

-- Explicit readback of the historical physical receipt; depends solely on
-- [Z,F,E], rather than the solver degree or a submitted witness.
def readTime3631 : Term 3 :=
  substTerm ![z,.var 0,z,.var 1,z,.var 2] horizonTerm3582

def emitA3631 (dec:PaidTraceRep3582):Term 7 :=
  substTerm ![.var 6,.var 4,.var 3] dec.emit
def emitB3631 (dec:PaidTraceRep3582):Term 7 :=
  substTerm ![.var 6,.var 4,.var 1] dec.emit

def readAt5_3631 (dec:PaidTraceRep3582):Term 5 :=
  substTerm ![rawEmit5_3622 dec,.var 2,.var 4] readTime3631
def readA3631 (dec:PaidTraceRep3582):Term 7 :=
  substTerm ![emitA3631 dec,.var 4,.var 6] readTime3631
def readB3631 (dec:PaidTraceRep3582):Term 7 :=
  substTerm ![emitB3631 dec,.var 4,.var 6] readTime3631

def readbackLaw3631 (dec:PaidTraceRep3582):OpenFormula 5 :=
  .imp (paidBaselineAtom3590 dec) (.eq (readAt5_3631 dec) (.var 1))
def emitUniqueLaw3631 (dec:PaidTraceRep3582):OpenFormula 7 :=
  .imp (.and (openSub canonMapA3574 (paidBaselineAtom3590 dec))
             (openSub canonMapB3574 (paidBaselineAtom3590 dec)))
    (.eq (emitA3631 dec) (emitB3631 dec))

theorem readback_subA3631 (dec:PaidTraceRep3582):
    substTerm canonMapA3574 (readAt5_3631 dec)=readA3631 dec:=by
  unfold readAt5_3631 readA3631
  rw [term_comp3622]
  congr 1;funext j;fin_cases j
  · unfold subComp3622 rawEmit5_3622 emitA3631
    change substTerm canonMapA3574 (substTerm _ dec.emit)=_
    rw [term_comp3622];congr 1;funext i;fin_cases i <;> rfl
  · rfl
  · rfl

theorem readback_subB3631 (dec:PaidTraceRep3582):
    substTerm canonMapB3574 (readAt5_3631 dec)=readB3631 dec:=by
  unfold readAt5_3631 readB3631
  rw [term_comp3622]
  congr 1;funext j;fin_cases j
  · unfold subComp3622 rawEmit5_3622 emitB3631
    change substTerm canonMapB3574 (substTerm _ dec.emit)=_
    rw [term_comp3622];congr 1;funext i;fin_cases i <;> rfl
  · rfl
  · rfl

theorem plug_weaken3631 : ∀{n:Nat}(a t:Term n),
    substTerm (plug a) (weaken t)=t
  | _,a,.var i => rfl
  | _,a,.app f ts => by
    change Term.app f _=Term.app f _
    congr 1;funext j;exact plug_weaken3631 a (ts j)

theorem term_congr3631 {n:Nat}{Γ:List (Form n)}(t:Term 3)
    (a b f e:Term n)(h:Derives Γ (.eq a b)):
    Derives Γ (.eq (substTerm ![a,f,e] t) (substTerm ![b,f,e] t)):=by
  let c:=substTerm ![a,f,e] t
  let P:Form (n+1):=.eq (weaken c) (substTerm ![.var 0,weaken f,weaken e] t)
  have hp (x:Term n):instanceOf P x=.eq c (substTerm ![x,f,e] t):=by
    unfold instanceOf P
    simp only [subst,plug_weaken3631,term_comp3622]
    congr 2
    funext i;fin_cases i
    · rfl
    · exact plug_weaken3631 x f
    · exact plug_weaken3631 x e
  have hr:Derives Γ (instanceOf P a):=by rw [hp];exact Derives.eqRefl c
  have hh:=Derives.eqReplace P a b h hr
  rwa [hp] at hh

theorem eq_symm3631 {n:Nat}{Γ:List (Form n)}{a b:Term n}
    (h:Derives Γ (.eq a b)):Derives Γ (.eq b a):=by
  let P:Form (n+1):=.eq (.var 0) (weaken a)
  have he (x:Term n):instanceOf P x=.eq x a:=by
    unfold instanceOf P; simp [subst,substTerm,plug,plug_weaken3631]
  have hr:Derives Γ (instanceOf P a):=by rw [he];exact Derives.eqRefl a
  have hh:=Derives.eqReplace P a b h hr
  rwa [he] at hh

theorem eq_trans3631 {n:Nat}{Γ:List (Form n)}{a b c:Term n}
    (h:Derives Γ (.eq a b))(h':Derives Γ (.eq b c)):Derives Γ (.eq a c):=by
  let P:Form (n+1):=.eq (weaken a) (.var 0)
  have he (x:Term n):instanceOf P x=.eq a x:=by
    unfold instanceOf P; simp [subst,substTerm,plug,plug_weaken3631]
  have hr:Derives Γ (instanceOf P b):=by rwa [he]
  have hh:=Derives.eqReplace P b c h' hr
  rwa [he] at hh

-- The raw trace equality law follows from time equality by term congruence,
-- no arithmetic law or semantic interpretation needed.
theorem emit_unique_from_time3631 (dec:PaidTraceRep3582)
    (h:Derives [] (embedOpen (paidTimeUniqueLaw3590 dec))):
    Derives [] (embedOpen (emitUniqueLaw3631 dec)):=by
  apply Derives.impI
  let Γ:List (Form 7):=[.and (embedOpen (openSub canonMapA3574 (paidBaselineAtom3590 dec)))
    (embedOpen (openSub canonMapB3574 (paidBaselineAtom3590 dec)))]
  have hb:Derives Γ (.and (embedOpen (openSub canonMapA3574 (paidBaselineAtom3590 dec)))
    (embedOpen (openSub canonMapB3574 (paidBaselineAtom3590 dec)))):=Derives.hyp (by simp [Γ])
  have ht:Derives Γ (.eq (.var 3) (.var 1)):=Derives.impE (Derives.weak (by simp) h) hb
  -- dec.emit has its time slot last; rotate the inputs using a literal substitution.
  let r:Term 3:=substTerm ![.var 2,.var 1,.var 0] dec.emit
  have hcong:=term_congr3631 r (.var 3) (.var 1) (.var 4) (.var 6) ht
  unfold r at hcong
  rw [term_comp3622,term_comp3622] at hcong
  have hA:subComp3622 ![.var 2,.var 1,.var 0] (![.var 3,.var 4,.var 6]:Sub 3 7) =
      ![.var 6,.var 4,.var 3]:=by funext j;fin_cases j <;> rfl
  have hB:subComp3622 ![.var 2,.var 1,.var 0] (![.var 1,.var 4,.var 6]:Sub 3 7) =
      ![.var 6,.var 4,.var 1]:=by funext j;fin_cases j <;> rfl
  rw [hA,hB] at hcong
  exact hcong

theorem time_unique_from_emit_readback3631 (dec:PaidTraceRep3582)
    (hr:Derives [] (embedOpen (readbackLaw3631 dec)))
    (he:Derives [] (embedOpen (emitUniqueLaw3631 dec))):
    Derives [] (embedOpen (paidTimeUniqueLaw3590 dec)):=by
  apply Derives.impI
  let Γ:List (Form 7):=[.and (embedOpen (openSub canonMapA3574 (paidBaselineAtom3590 dec)))
    (embedOpen (openSub canonMapB3574 (paidBaselineAtom3590 dec)))]
  have hboth:Derives Γ (.and (embedOpen (openSub canonMapA3574 (paidBaselineAtom3590 dec)))
    (embedOpen (openSub canonMapB3574 (paidBaselineAtom3590 dec)))):=Derives.hyp (by simp [Γ])
  have hz:Derives Γ (.eq (emitA3631 dec) (emitB3631 dec)):=Derives.impE (Derives.weak (by simp) he) hboth
  have hA:=Derives.sub canonMapA3574 hr
  have hB:=Derives.sub canonMapB3574 hr
  simp only [List.map_nil,readbackLaw3631,embedOpen,subst,open_embed_sub3622,readback_subA3631,readback_subB3631] at hA hB
  have h1:Derives Γ (.eq (readA3631 dec) (.var 3)):=Derives.impE (Derives.weak (by simp) hA) (Derives.andL hboth)
  have h2:Derives Γ (.eq (readB3631 dec) (.var 1)):=Derives.impE (Derives.weak (by simp) hB) (Derives.andR hboth)
  have h3:Derives Γ (.eq (readA3631 dec) (readB3631 dec)):=term_congr3631 readTime3631 _ _ _ _ hz
  exact eq_trans3631 (eq_symm3631 h1) (eq_trans3631 h3 h2)

theorem time_emit_derives_iff3631 (dec:PaidTraceRep3582)
    (hr:Derives [] (embedOpen (readbackLaw3631 dec))):
    Derives [] (embedOpen (paidTimeUniqueLaw3590 dec))↔
      Derives [] (embedOpen (emitUniqueLaw3631 dec)):=
  ⟨emit_unique_from_time3631 dec,time_unique_from_emit_readback3631 dec hr⟩

#print axioms readback_subA3631
#print axioms readback_subB3631
#print axioms term_congr3631
#print axioms emit_unique_from_time3631
#print axioms time_unique_from_emit_readback3631
#print axioms time_emit_derives_iff3631
end
end G3510
