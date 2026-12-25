import PaperIIControllerWordOps
import PaperIIControllerStripEmit
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerRepOn
open PaperI.Native PCMKernelClosure PCMWordCompFull PCMRecordFields
open ControllerWordOps ControllerUnaryDivision
open PCMRecordLengthOrder PCMRecordSlices PCMTraceDims
open CanonicalClockNative (U)
open ConePack
noncomputable section

def WR {α:Type} (enc:α→Word)(D:α→Prop)(f:α→Word):Prop:=
  ∃ g:Word→Word,WRep g ∧ ∀ x,D x→g (enc x)=f x
def NR {α:Type} (enc:α→Word)(D:α→Prop)(f:α→Nat):Prop:=WR enc D (fun x=>U (f x))
def BR {α:Type} (enc:α→Word)(D:α→Prop)(f:α→Bool):Prop:=
  ∃ g:Word→Bool,BRep g ∧ ∀ x,D x→g (enc x)=f x

variable {α:Type}{enc:α→Word}{D E:α→Prop}

theorem wr_mono {f:α→Word}(h:WR enc D f)(he:∀ x,E x→D x):WR enc E f:=by
  obtain ⟨g,hg,eg⟩:=h
  exact ⟨g,hg,fun x hx=>eg x (he x hx)⟩
theorem nr_mono {f:α→Nat}(h:NR enc D f)(he:∀ x,E x→D x):NR enc E f:=wr_mono h he
theorem br_mono {f:α→Bool}(h:BR enc D f)(he:∀ x,E x→D x):BR enc E f:=by
  obtain ⟨g,hg,eg⟩:=h
  exact ⟨g,hg,fun x hx=>eg x (he x hx)⟩
theorem wr_congr {f g:α→Word}(h:WR enc D f)(he:∀ x,D x→f x=g x):WR enc D g:=by
  obtain ⟨F,hF,eF⟩:=h
  exact ⟨F,hF,fun x hx=>(eF x hx).trans (he x hx)⟩
theorem nr_congr {f g:α→Nat}(h:NR enc D f)(he:∀ x,D x→f x=g x):NR enc D g:=
  wr_congr h (fun x hx=>congrArg U (he x hx))
theorem br_congr {f g:α→Bool}(h:BR enc D f)(he:∀ x,D x→f x=g x):BR enc D g:=by
  obtain ⟨F,hF,eF⟩:=h
  exact ⟨F,hF,fun x hx=>(eF x hx).trans (he x hx)⟩

theorem wr_const (a:Word):WR enc D (fun _=>a):=⟨fun _=>a,ProducerBasic.const_rep a,fun _ _=>rfl⟩
theorem nr_const (a:Nat):NR enc D (fun _=>a):=wr_const _
theorem wr_input:WR enc D enc:=⟨id,PCMIdentity.identity_rep,fun _ _=>rfl⟩
theorem wr_comp {f:α→Word}(h:WR enc D f)(g:WF)(hg:WRep g):WR enc D (fun x=>g (f x)):=by
  obtain ⟨F,hF,eF⟩:=h
  exact ⟨fun w=>g (F w),wordComp g F hg hF,fun x hx=>congrArg g (eF x hx)⟩
theorem nr_len {f:α→Word}(h:WR enc D f):NR enc D (fun x=>(f x).length):=
  wr_comp h (fun w=>U w.length) ProducerBasic.unary_rep
theorem wr_append {f g:α→Word}(hf:WR enc D f)(hg:WR enc D g):WR enc D (fun x=>f x++g x):=by
  obtain ⟨F,hF,eF⟩:=hf
  obtain ⟨G,hG,eG⟩:=hg
  exact ⟨plus F G,plus_rep _ _ hF hG,fun x hx=>by rw [plus,eF x hx,eG x hx]⟩
theorem wr_pair {f g:α→Word}(hf:WR enc D f)(hg:WR enc D g):WR enc D (fun x=>pairRaw (f x) (g x)):=by
  obtain ⟨F,hF,eF⟩:=hf
  obtain ⟨G,hG,eG⟩:=hg
  exact ⟨fun w=>pairRaw (F w) (G w),PCMPairFull.pair _ _ hF hG,fun x hx=>by dsimp only;rw [eF x hx,eG x hx]⟩
theorem nr_add {f g:α→Nat}(hf:NR enc D f)(hg:NR enc D g):NR enc D (fun x=>f x+g x):=by
  obtain ⟨F,hF,eF⟩:=hf
  obtain ⟨G,hG,eG⟩:=hg
  exact ⟨plus F G,plus_rep _ _ hF hG,fun x hx=>plus_U _ _ _ _ _ (eF x hx) (eG x hx)⟩
theorem nr_mul {f g:α→Nat}(hf:NR enc D f)(hg:NR enc D g):NR enc D (fun x=>f x*g x):=by
  obtain ⟨F,hF,eF⟩:=hf
  obtain ⟨G,hG,eG⟩:=hg
  exact ⟨times F G,times_rep _ _ hF hG,fun x hx=>by rw [times_U,eF x hx,eG x hx];simp [U]⟩
theorem nr_div {f:α→Nat}(h:NR enc D f)(d:Nat)(hd:0<d):NR enc D (fun x=>f x/d):=by
  obtain ⟨F,hF,eF⟩:=h
  exact ⟨div d F,div_rep _ _ hF,fun x hx=>by rw [div,eF x hx,divConst_exact _ _ hd];simp [U]⟩
theorem nr_mod {f:α→Nat}(h:NR enc D f)(d:Nat)(hd:0<d):NR enc D (fun x=>f x%d):=by
  obtain ⟨F,hF,eF⟩:=h
  exact ⟨mod d F,mod_rep _ _ hF,fun x hx=>by rw [mod,eF x hx,modConst_exact _ _ hd];simp [U]⟩
theorem nr_sub {f g:α→Nat}(hf:NR enc D f)(hg:NR enc D g):NR enc D (fun x=>f x-g x):=by
  obtain ⟨F,hF,eF⟩:=hf
  obtain ⟨G,hG,eG⟩:=hg
  let p:=lenLE G F
  let H:=sel p (dropBy G F) (num 0)
  have hH:WRep H:=sel_rep _ _ _ (lenLE_rep _ _ hG hF) (dropBy_rep _ _ hG hF) (num_rep _)
  refine ⟨H,hH,fun x hx=>?_⟩
  have hf':F (enc x)=U (f x):=eF x hx
  have hg':G (enc x)=U (g x):=eG x hx
  by_cases h:g x≤f x
  · have hp:p (enc x)=true:=(lenLE_exact _ _ _).mpr (by simp [hf',hg',U,h])
    unfold H sel
    rw [if_pos hp,dropBy_exact _ _ _ (by simp [hf',hg',U,h]),hf',hg']
    simp [U,List.drop_replicate]
  · have hp:p (enc x)=false:=Bool.eq_false_iff.mpr (fun e=>h (by simpa [p,hf',hg',U] using (lenLE_exact _ _ _).mp e))
    unfold H sel
    rw [if_neg (by simp [hp])]
    simp [num,U,show f x-g x=0 by omega]
theorem nr_min {f g:α→Nat}(hf:NR enc D f)(hg:NR enc D g):NR enc D (fun x=>min (f x) (g x)):=by
  obtain ⟨F,hF,eF⟩:=hf
  obtain ⟨G,hG,eG⟩:=hg
  exact ⟨minU F G,minU_rep _ _ hF hG,fun x hx=>minU_exact _ _ _ _ _ (eF x hx) (eG x hx)⟩
theorem nr_lt {f g:α→Nat}(hf:NR enc D f)(hg:NR enc D g):BR enc D (fun x=>decide (f x<g x)):=by
  obtain ⟨F,hF,eF⟩:=hf
  obtain ⟨G,hG,eG⟩:=hg
  refine ⟨lt F G,lt_rep _ _ hF hG,fun x hx=>?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [lt,PCMNativeUnpair1065.less_exact,eF x hx,eG x hx]
  simp [U]
theorem nr_eq {f g:α→Nat}(hf:NR enc D f)(hg:NR enc D g):BR enc D (fun x=>decide (f x=g x)):=by
  obtain ⟨F,hF,eF⟩:=hf
  obtain ⟨G,hG,eG⟩:=hg
  refine ⟨eq F G,eq_rep _ _ hF hG,fun x hx=>?_⟩
  unfold eq PCMRecordHeadStep.eqW eqPair
  rw [left_pair,right_pair,eF x hx,eG x hx]
  exact CanonicalClockNative.unary_eq _ _
theorem wr_ite {p:α→Bool}{f g:α→Word}
    (hp:BR enc D p)(hf:WR enc (fun x=>D x∧p x=true) f)(hg:WR enc (fun x=>D x∧p x=false) g):
    WR enc D (fun x=>if p x then f x else g x):=by
  obtain ⟨P,hP,eP⟩:=hp
  obtain ⟨F,hF,eF⟩:=hf
  obtain ⟨G,hG,eG⟩:=hg
  refine ⟨sel P F G,sel_rep _ _ _ hP hF hG,fun x hx=>?_⟩
  cases h:p x
  · simp [sel,eP x hx,h,eG x ⟨hx,h⟩]
  · simp [sel,eP x hx,h,eF x ⟨hx,h⟩]
theorem nr_ite {p:α→Bool}{f g:α→Nat}
    (hp:BR enc D p)(hf:NR enc (fun x=>D x∧p x=true) f)(hg:NR enc (fun x=>D x∧p x=false) g):
    NR enc D (fun x=>if p x then f x else g x):=
  wr_congr (wr_ite hp hf hg) (fun x hx=>by cases h:p x <;> simp [h])
theorem nr_if {p:α→Prop}[DecidablePred p]{f g:α→Nat}
    (hp:BR enc D (fun x=>decide (p x)))(hf:NR enc (fun x=>D x∧p x) f)(hg:NR enc (fun x=>D x∧¬p x) g):
    NR enc D (fun x=>if p x then f x else g x):=by
  have hA:=nr_mono hf (E:=fun x=>D x∧decide (p x)=true) (fun x hx=>⟨hx.1,of_decide_eq_true hx.2⟩)
  have hB:=nr_mono hg (E:=fun x=>D x∧decide (p x)=false) (fun x hx=>⟨hx.1,of_decide_eq_false hx.2⟩)
  exact nr_congr (nr_ite hp hA hB) (fun x hx=>by by_cases h:p x <;> simp [h])

theorem wr_lookup {f:α→Nat}{L:α→List Word}(hf:NR enc D f)
    (hL:WR enc D (fun x=>encode (L x)))(hd:∀ x,D x→f x<(L x).length):
    WR enc D (fun x=>(L x).getD (f x) []):=by
  obtain ⟨F,hF,eF⟩:=hf
  obtain ⟨G,hG,eG⟩:=hL
  refine ⟨fun w=>PCMIndexFull.lookup (pairRaw (F w) (G w)),
    wordComp PCMIndexFull.lookup (fun w=>pairRaw (F w) (G w)) PCMIndexFull.lookup_rep (PCMPairFull.pair _ _ hF hG),?_⟩
  intro x hx
  dsimp only
  rw [eF x hx,eG x hx,PCMIndexFull.lookup_encoded]
  simp [U,List.getD_eq_getElem?_getD]

theorem nr_finite {f:α→Nat}(hf:NR enc D f)(N:Nat)(g:Nat→Nat)
    (hd:∀ x,D x→f x<N):NR enc D (fun x=>g (f x)):=by
  let L:List Word:=(List.range N).map (fun i=>U (g i))
  have hL:WR enc D (fun _=>encode L):=wr_const _
  have h:=wr_lookup hf hL (fun x hx=>by simpa [L] using hd x hx)
  refine wr_congr h (fun x hx=>?_ )
  have hi:f x<N:=hd x hx
  simp [L,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]

theorem nr_width {f:α→Nat}(hf:NR enc D f):NR enc D (fun x=>width (f x)):=by
  obtain ⟨F,hF,eF⟩:=hf
  refine ⟨fun w=>U (widthOf F w).length,
    wordComp (fun w=>U w.length) (widthOf F) ProducerBasic.unary_rep (widthOf_rep _ hF),?_⟩
  intro x hx
  dsimp only
  rw [widthOf_len,eF x hx];simp [U]
theorem wr_binary {f g:α→Nat}(hf:NR enc D f)(hg:NR enc D g)(h:∀ x,D x→f x<2^(g x)):
    WR enc D (fun x=>beBits (g x) (f x)):=by
  obtain ⟨F,hF,eF⟩:=hf
  obtain ⟨G,hG,eG⟩:=hg
  refine ⟨binary F G,binary_rep _ _ hF hG,fun x hx=>?_⟩
  rw [binary_exact _ _ _ (by rw [eF x hx,eG x hx];simpa [U] using h x hx),eF x hx,eG x hx]
  simp [U]

#print axioms wr_mono
#print axioms wr_congr
#print axioms wr_const
#print axioms wr_input
#print axioms wr_comp
#print axioms nr_len
#print axioms wr_append
#print axioms wr_pair
#print axioms nr_add
#print axioms nr_mul
#print axioms nr_div
#print axioms nr_mod
#print axioms nr_min
#print axioms nr_lt
#print axioms nr_eq
#print axioms wr_ite
#print axioms nr_ite
#print axioms nr_width
#print axioms nr_sub
#print axioms nr_finite
#print axioms nr_if
#print axioms wr_lookup
#print axioms wr_binary
end
end ATG.PaperII.ControllerRepOn
