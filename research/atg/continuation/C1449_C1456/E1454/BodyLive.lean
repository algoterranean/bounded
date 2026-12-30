import ExtendBodyLink
/-! Strict actual preterminal path of all occupied-aux row-body copying
and linked physical width extension. -/
namespace ATG.PaperII.BodyLive1454
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.AuxRowPad1446 (cfg)
open ATG.PaperII.RowPadNative1333 (padBit padRows widenPad)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.WidthRegister1341 (widthHeader)
open ATG.PaperII.Comparator (branchCode branchCfg branch_live_id)
open ATG.PaperII.WidthBodyLink1341 (suffix_iteration)
open ATG.PaperII.DispatchReaderLink1397 (prefix_iter)
set_option linter.unusedSimpArgs false

theorem state_of (mir pad:Bool) (T w s h p:Nat) (o:Bits):(cfg mir pad T w s h p o).state=s:=by cases mir <;> rfl

theorem row_live (mir pad:Bool) (p r z o:Bits) (T w j:Nat) (hr:r.length=w) (hw:0<w) (hT:w+1≤T) (hj:j≤2*w+3):
    (iterate (step .search (some (AuxRowPad1446.code mir pad)) (p++r++z)) (cfg mir pad T w 0 (p.length+1) 1 o) j).state<3:=by
  let F:=p++r++z
  let G:=step .search (some (AuxRowPad1446.code mir pad)) F
  let h:=p.length+w+1
  let a:=o++padBit pad
  have h0:iterate G (cfg mir pad T w 0 (p.length+1) 1 o) 1=cfg mir pad T w 1 (p.length+1) 1 a:=AuxRowPad1446.row_start mir pad p r z o T w (by omega) hw hT
  have h1:iterate G (cfg mir pad T w 1 (p.length+1) 1 a) w=cfg mir pad T w 1 h (w+1) (a++r):=by
    simpa [h,G,F,List.take_of_length_le (by omega:r.length≤w)] using AuxRowPad1446.row_copy_all mir pad p r z a T w w hr (Nat.le_refl _) hT
  have hh:h≤F.length+1:=by simp [h,F,hr]
  have h2:iterate G (cfg mir pad T w 1 h (w+1) (a++r)) 1=cfg mir pad T w 2 h w (a++r):=AuxRowPad1446.row_boundary mir pad F (a++r) T w h hT hh
  have h3:iterate G (cfg mir pad T w 2 h w (a++r)) w=cfg mir pad T w 2 h 0 (a++r):=by simpa using AuxRowPad1446.rewind_all mir pad F (a++r) T w h w w (Nat.le_refl _) (Nat.le_refl _) hT hh
  have h4:iterate G (cfg mir pad T w 2 h 0 (a++r)) 1=cfg mir pad T w 0 h 1 (a++r):=AuxRowPad1446.rewind_done mir pad F (a++r) T w h hh
  change (iterate G _ j).state<3
  by_cases hz:j=0
  · subst j;rw [iterate,state_of];decide
  · by_cases hp:j≤w+1
    · rw [show j=1+(j-1) by omega,iterate_add,h0,AuxRowPad1446.row_copy_all mir pad p r z a T w (j-1) hr (by omega) hT,state_of];decide
    · by_cases hq:j≤2*w+2
      · let k:=j-(1+w+1)
        have hk:k≤w:=by dsimp [k];omega
        rw [show j=(1+w+1)+k by dsimp [k];omega,iterate_add G _ (1+w+1) k,iterate_add G _ (1+w) 1,iterate_add G _ 1 w,h0,h1,h2,AuxRowPad1446.rewind_all mir pad F (a++r) T w h w k (Nat.le_refl _) hk hT hh,state_of];decide
      · rw [show j=(((1+w)+1)+w)+1 by omega,iterate_add G _ (((1+w)+1)+w) 1,iterate_add G _ ((1+w)+1) w,iterate_add G _ (1+w) 1,iterate_add G _ 1 w,h0,h1,h2,h3,h4,state_of];decide

theorem rows_live (mir pad:Bool) (p z o:Bits) (rs:List Bits) (T w j:Nat)
    (hr:∀ r∈rs,r.length=w) (hw:0<w) (hT:w+1≤T) (hj:j≤rs.length*(2*w+3)):
    (iterate (step .search (some (AuxRowPad1446.code mir pad)) (p++rs.flatten++z)) (cfg mir pad T w 0 (p.length+1) 1 o) j).state<3:=by
  induction rs generalizing p o j with
  | nil=>
    have hz:j=0:=by simpa using hj
    subst j
    rw [iterate,state_of];decide
  | cons r rs ih=>
    have hR:r.length=w:=hr _ (by simp)
    have hRs:∀ a∈rs,a.length=w:=fun a ha=>hr _ (by simp [ha])
    have hF:p++(r::rs).flatten++z=p++r++(rs.flatten++z):=by simp [List.append_assoc]
    rw [hF]
    by_cases h:j≤2*w+3
    · exact row_live mir pad p r (rs.flatten++z) o T w j hR hw hT h
    · let k:=j-(2*w+3)
      have hk:k≤rs.length*(2*w+3):=by simp [List.length_cons,Nat.add_mul] at hj;dsimp [k];omega
      rw [show j=2*w+3+k by dsimp [k];omega,iterate_add,AuxRowPad1446.row_run mir pad p r (rs.flatten++z) o T w hR hw hT]
      have he:p++r++(rs.flatten++z)=(p++r)++rs.flatten++z:=by simp [List.append_assoc]
      rw [he]
      have hc:cfg mir pad T w 0 (p.length+w+1) 1 (o++padBit pad++r)=cfg mir pad T w 0 ((p++r).length+1) 1 (o++padBit pad++r):=by simp [hR]
      rw [hc]
      exact ih (p++r) (o++padBit pad++r) k hRs hk

theorem body_live (mir:Bool) (H:Code) (T j:Nat) (hH:Legal .search H) (hT:rowWidth .search H.q+1≤T)
    (hj:j<H.rows.length*(2*rowWidth .search H.q+3)+1):
    (iterate (step .search (some (AuxRowPad1446.code mir (widenPad H.q))) (widthHeader H.q++bodyBits .search H.q H.rows))
      (cfg mir (widenPad H.q) T (rowWidth .search H.q) 0 (H.q+2) 1 (widthHeader (H.q+2))) j).state<3:=by
  let rs:=H.rows.map (rowBits .search H.q)
  let p:=widthHeader H.q
  let w:=rowWidth .search H.q
  have hp:p.length=H.q+1:=by simp [p,widthHeader]
  have hR:∀ r∈rs,r.length=w:=by intro r hr;obtain ⟨R,hR,rfl⟩:=List.mem_map.mp hr;exact rowBits_length _ _ _ (hH.2.2 _ hR)
  have hw:0<w:=by unfold w rowWidth;simp [fields]
  have hk:j≤rs.length*(2*w+3):=by simp [rs,w];omega
  have hs:=rows_live mir (widenPad H.q) p [] (widthHeader (H.q+2)) rs T w j hR hw hT hk
  simpa [hp,rs,p,w,bodyBits,blocks] using hs

theorem live (mir:Bool) (H:Code) (T j:Nat) (hH:Legal .search H) (hT:rowWidth .search H.q+1≤T) (hj:j<ExtendBodyLink1446.elapsed H):
    (iterate (step .search (some (ExtendBodyLink1446.code mir (widenPad H.q))) (widthHeader H.q++bodyBits .search H.q H.rows))
      (ExtendWidth1446.C mir (widenPad H.q) T 0 (H.q+2) 0 (width H.q) (widthHeader (H.q+2))) j).state<18:=by
  let F:=widthHeader H.q++bodyBits .search H.q H.rows
  let o:=widthHeader (H.q+2)
  let i:=o.length+1
  have hh:H.q+2≤F.length+1:=by simp [F,widthHeader]
  have ho:o.length≤i:=by dsimp [i];omega
  have hi:1≤i:=by dsimp [i];omega
  have hw:width H.q+12≤T:=by change width H.q+12+1≤T at hT;omega
  by_cases h:j<2*width H.q+26
  · change (iterate (step .search (some (branchCode (ExtendWidth1446.code mir) (AuxRowPad1446.code mir (widenPad H.q)) 0 4)) F)
      (ExtendWidth1446.C mir (widenPad H.q) T 0 (H.q+2) 0 (width H.q) o) j).state<18
    rw [prefix_iter _ _ _ _ _ _ T i _ (ExtendWidth1446.legal _) (ExtendBodyLink1446.ready_ext mir _ F T _ _ i o hh ho) (by rw [ExtendWidth1446.state_of];change 0<15;decide)
      (fun k hk=>ExtendWidth1446.live mir _ F T _ _ k o hw hh (by omega))]
    have hs:=ExtendWidth1446.live mir (widenPad H.q) F T (H.q+2) (width H.q) j o hw hh h
    change (iterate _ _ j).state<(ExtendWidth1446.code mir).q at hs
    rw [branch_live_id _ _ _ _ hs]
    change (iterate _ _ j).state<15 at hs
    omega
  · let k:=j-(2*width H.q+26)
    have hk:k<H.rows.length*(2*rowWidth .search H.q+3)+1:=by dsimp [k,ExtendBodyLink1446.elapsed] at *;omega
    rw [show j=2*width H.q+26+k by dsimp [k];omega,iterate_add,ExtendBodyLink1446.linked_prefix mir (widenPad H.q) F T _ _ i o hw hh ho]
    change (iterate (step .search (some (branchCode (ExtendWidth1446.code mir) (AuxRowPad1446.code mir (widenPad H.q)) 0 4)) F)
      (shiftConfig (ExtendWidth1446.code mir).q (cfg mir (widenPad H.q) T (rowWidth .search H.q) 0 (H.q+2) 1 o)) k).state<18
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (ExtendWidth1446.legal _) (AuxRowPad1446.legal _ _) (ExtendBodyLink1446.ready_body mir _ F T _ _ i o hh ho hi)]
    have hs:=body_live mir H T k hH hT hk
    change 15+(iterate (step .search (some (AuxRowPad1446.code mir (widenPad H.q))) F) (cfg mir (widenPad H.q) T (rowWidth .search H.q) 0 (H.q+2) 1 o) k).state<18
    change (iterate (step .search (some (AuxRowPad1446.code mir (widenPad H.q))) F) (cfg mir (widenPad H.q) T (rowWidth .search H.q) 0 (H.q+2) 1 o) k).state<3 at hs
    omega

#print axioms row_live
#print axioms body_live
#print axioms live
end ATG.PaperII.BodyLive1454
