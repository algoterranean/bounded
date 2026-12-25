import PaperIIControllerTimedInput
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerTimedNative
open PaperI.Native PCMKernelClosure
open ControllerRepOn
open PCMSourceSimulator PCMVirtualSector
noncomputable section
abbrev A := PCMDecisionCounter.Action

structure CounterOn (D:Input→ Prop)(f:Input→ A):Prop where
  dest:N D (fun x=>(f x).dest)
  inputMove:N D (fun x=>(f x).inputMove)
  write:N D (fun x=>(f x).write)
  workMove:N D (fun x=>(f x).workMove)

variable {D E:Input→ Prop}

theorem counter_congr {f g:Input→ A}(h:CounterOn D f)(he:∀ x,D x→ f x=g x):CounterOn D g:=
  ⟨nr_congr h.dest (fun x hx=>congrArg PCMDecisionCounter.Action.dest (he x hx)),
   nr_congr h.inputMove (fun x hx=>congrArg PCMDecisionCounter.Action.inputMove (he x hx)),
   nr_congr h.write (fun x hx=>congrArg PCMDecisionCounter.Action.write (he x hx)),
   nr_congr h.workMove (fun x hx=>congrArg PCMDecisionCounter.Action.workMove (he x hx))⟩
theorem counter_mono {f:Input→ A}(h:CounterOn D f)(he:∀ x,E x→ D x):CounterOn E f:=
  ⟨nr_mono h.dest he,nr_mono h.inputMove he,nr_mono h.write he,nr_mono h.workMove he⟩
theorem counter_fields {d i w m:Input→ Nat}(hd:N D d)(hi:N D i)(hw:N D w)(hm:N D m):
    CounterOn D (fun x=>⟨d x,i x,w x,m x⟩):=⟨hd,hi,hw,hm⟩
theorem counter_shift {f:Input→ A}{o:Input→ Nat}(hf:CounterOn D f)(ho:N D o):
    CounterOn D (fun x=>shifted (o x) (f x)):=⟨nr_add ho hf.dest,hf.inputMove,hf.write,hf.workMove⟩
theorem counter_if {p:Input→ Prop}[DecidablePred p]{f g:Input→ A}
    (hp:B D (fun x=>decide (p x)))(hf:CounterOn (fun x=>D x∧p x) f)(hg:CounterOn (fun x=>D x∧¬p x) g):
    CounterOn D (fun x=>if p x then f x else g x):=by
  refine ⟨?_,?_,?_,?_⟩
  · exact nr_congr (nr_if hp hf.dest hg.dest) (fun x hx=>by by_cases h:p x <;> simp [h])
  · exact nr_congr (nr_if hp hf.inputMove hg.inputMove) (fun x hx=>by by_cases h:p x <;> simp [h])
  · exact nr_congr (nr_if hp hf.write hg.write) (fun x hx=>by by_cases h:p x <;> simp [h])
  · exact nr_congr (nr_if hp hf.workMove hg.workMove) (fun x hx=>by by_cases h:p x <;> simp [h])

theorem counter_finite {f:Input→ Nat}(hf:N D f)(n:Nat)(g:Nat→ A)
    (hb:∀ x,D x→ f x<n):CounterOn D (fun x=>g (f x)):=
  ⟨nr_finite hf n (fun i=>(g i).dest) hb,
   nr_finite hf n (fun i=>(g i).inputMove) hb,
   nr_finite hf n (fun i=>(g i).write) hb,
   nr_finite hf n (fun i=>(g i).workMove) hb⟩

/-- Fixed read macro table of finite actions, indexed by the genuine
physical local state and actual input/work sensors. This lookup is a
literal finite list, not an evaluator oracle. -/
theorem reader_on {p:Input→ Nat}(hp:N D p)(hB:∀ x,D x→ p x<readWidth):
    CounterOn D (fun x=>PCMFiveSector.action (p x) (inp x) (work x)):=by
  let f:=fun x:Input=>12*p x+3*inp x+work x
  have hF:N D f:=nr_add (nr_add (nr_mul (nr_const 12) hp) (nr_mul (nr_const 3) n_inp)) n_work
  have hB':∀ x,D x→ f x<12*readWidth:=by
    intro x hx
    have h1:=hB x hx;have h2:=inp_bound x;have h3:=work_bound x
    dsimp [f];omega
  refine counter_congr (counter_finite hF (12*readWidth)
    (fun j=>PCMFiveSector.action (j/12) (j%12/3) (j%3)) hB') ?_
  intro x hx
  have h1:=inp_bound x;have h2:=work_bound x
  have h3:f x/12=p x:=by dsimp [f];omega
  have h4:f x%12/3=inp x:=by dsimp [f];omega
  have h5:f x%3=work x:=by dsimp [f];omega
  dsimp only
  rw [h3,h4,h5]

theorem back_on {p:Input→ Nat}(hp:N D p)(hB:∀ x,D x→ p x<20):
    CounterOn D (fun x=>PCMLinkPasses.backAction (p x) (work x)):=by
  let f:=fun x:Input=>3*p x+work x
  have hF:N D f:=nr_add (nr_mul (nr_const 3) hp) n_work
  have hB':∀ x,D x→ f x<60:=by intro x hx;have h:=hB x hx;have h2:=work_bound x;dsimp [f];omega
  refine counter_congr (counter_finite hF 60 (fun j=>PCMLinkPasses.backAction (j/3) (j%3)) hB') ?_
  intro x hx
  have h:=work_bound x
  have h1:f x/3=p x:=by dsimp [f];omega
  have h2:f x%3=work x:=by dsimp [f];omega
  dsimp only
  rw [h1,h2]

theorem writer_on {u v p:Input→ Nat}(hu:N D u)(hv:N D v)(hp:N D p)
    (hU:∀ x,D x→ u x<3)(hV:∀ x,D x→ v x<3)(hP:∀ x,D x→ p x<18):
    CounterOn D (fun x=>writer (u x) (v x) (p x) (work x)):=by
  let f:=fun x:Input=>162*u x+54*v x+3*p x+work x
  have hF:N D f:=nr_add (nr_add (nr_add (nr_mul (nr_const 162) hu)
    (nr_mul (nr_const 54) hv)) (nr_mul (nr_const 3) hp)) n_work
  have hB:∀ x,D x→ f x<486:=by
    intro x hx;have h1:=hU x hx;have h2:=hV x hx;have h3:=hP x hx;have h4:=work_bound x
    dsimp [f];omega
  refine counter_congr (counter_finite hF 486 (fun j=>writer (j/162) (j%162/54) (j%54/3) (j%3)) hB) ?_
  intro x hx
  have h1:=hV x hx;have h2:=hP x hx;have h3:=work_bound x
  have h4:f x/162=u x:=by dsimp [f];omega
  have h5:f x%162/54=v x:=by dsimp [f];omega
  have h6:f x%54/3=p x:=by dsimp [f];omega
  have h7:f x%3=work x:=by dsimp [f];omega
  dsimp only
  rw [h4,h5,h6,h7]

#print axioms counter_congr
#print axioms counter_mono
#print axioms counter_fields
#print axioms counter_shift
#print axioms counter_if
#print axioms counter_finite
#print axioms reader_on
#print axioms back_on
#print axioms writer_on
end
end ATG.PaperII.ControllerTimedNative
