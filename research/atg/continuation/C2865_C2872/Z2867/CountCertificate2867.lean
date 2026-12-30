import PaperII
namespace Z2867
open ATG.PaperII
abbrev Checker := Word→Word→Bool
structure CountingBridge where
  form : Word→Word
  ordinary : Checker
  cert : Checker
  output : Word→Word→Option Nat
  count : Word→Nat
  resolution : Word→Word
  resolution_ok : ∀ F, ordinary (form F) (resolution F)=true
  exact_count : ∀ F w, cert (form F) w=true→output F w=some (count F)

def graphCheck (B:CountingBridge)(F w:Word)(v:Nat):Bool:=
  B.cert (B.form F) w && (B.output F w==some v)
def lowerCheck (B:CountingBridge)(F w:Word)(v:Nat):Bool:=
  B.cert (B.form F) w &&
    match B.output F w with | some t=>decide (v≤t) | none=>false
def upperCheck (B:CountingBridge)(F w:Word)(v:Nat):Bool:=
  B.cert (B.form F) w &&
    match B.output F w with | some t=>decide (t<v) | none=>false

theorem graph_sound (B:CountingBridge)(F w:Word)(v:Nat)
    (h:graphCheck B F w v=true):B.count F=v:=by
  simp only [graphCheck,Bool.and_eq_true,beq_iff_eq] at h
  rw [B.exact_count F w h.1] at h
  exact Option.some.inj h.2

theorem lower_sound (B:CountingBridge)(F w:Word)(v:Nat)
    (h:lowerCheck B F w v=true):v≤B.count F:=by
  simp only [lowerCheck,Bool.and_eq_true] at h
  rw [B.exact_count F w h.1] at h
  simpa using h.2

theorem upper_sound (B:CountingBridge)(F w:Word)(v:Nat)
    (h:upperCheck B F w v=true):B.count F<v:=by
  simp only [upperCheck,Bool.and_eq_true] at h
  rw [B.exact_count F w h.1] at h
  simpa using h.2

-- A short certificate for every input is necessary, not an efficient
-- translator. Each certificate itself yields both yes/no PP thresholds.
def SizeTransfer (P Q:Checker)(R:Nat→Nat):Prop :=
    ∀ F z,P F z=true→∃w,Q F w=true∧w.length≤R (max F.length z.length)

theorem graph_size (B:CountingBridge)(R:Nat→Nat)
    (hs:SizeTransfer B.ordinary B.cert R)(F:Word):
    ∃w,graphCheck B F w (B.count F)=true∧
       w.length≤R (max (B.form F).length (B.resolution F).length):=by
  obtain ⟨w,hw,hl⟩:=hs (B.form F) (B.resolution F) (B.resolution_ok F)
  exact ⟨w,by simp [graphCheck,hw,B.exact_count F w hw],hl⟩

theorem threshold_size (B:CountingBridge)(R:Nat→Nat)
    (hs:SizeTransfer B.ordinary B.cert R)(F:Word)(v:Nat):
    if v≤B.count F then
      ∃w,lowerCheck B F w v=true∧
        w.length≤R (max (B.form F).length (B.resolution F).length)
    else
      ∃w,upperCheck B F w v=true∧
        w.length≤R (max (B.form F).length (B.resolution F).length):=by
  obtain ⟨w,hw,hl⟩:=hs (B.form F) (B.resolution F) (B.resolution_ok F)
  have hx:=B.exact_count F w hw
  split
  · rename_i h
    exact ⟨w,by simp [lowerCheck,hw,hx,h],hl⟩
  · rename_i h
    exact ⟨w,by simp [upperCheck,hw,hx,Nat.lt_of_not_ge h],hl⟩

theorem count_graph_iff (B:CountingBridge)(R:Nat→Nat)
    (hs:SizeTransfer B.ordinary B.cert R)(F:Word)(v:Nat):
    B.count F=v ↔
    ∃w,graphCheck B F w v=true∧
      w.length≤R (max (B.form F).length (B.resolution F).length):=by
  constructor
  · intro hv
    rw [←hv]
    exact graph_size B R hs F
  · rintro ⟨w,hw,_⟩
    exact graph_sound B _ _ _ hw

theorem threshold_ge_iff (B:CountingBridge)(R:Nat→Nat)
    (hs:SizeTransfer B.ordinary B.cert R)(F:Word)(v:Nat):
    v≤B.count F ↔
    ∃w,lowerCheck B F w v=true∧
      w.length≤R (max (B.form F).length (B.resolution F).length):=by
  constructor
  · intro h
    simpa [h] using threshold_size B R hs F v
  · rintro ⟨w,hw,_⟩
    exact lower_sound B _ _ _ hw

theorem threshold_lt_iff (B:CountingBridge)(R:Nat→Nat)
    (hs:SizeTransfer B.ordinary B.cert R)(F:Word)(v:Nat):
    B.count F<v ↔
    ∃w,upperCheck B F w v=true∧
      w.length≤R (max (B.form F).length (B.resolution F).length):=by
  constructor
  · intro h
    simpa [Nat.not_le.mpr h] using threshold_size B R hs F v
  · rintro ⟨w,hw,_⟩
    exact upper_sound B _ _ _ hw

#print axioms graph_sound
#print axioms lower_sound
#print axioms upper_sound
#print axioms graph_size
#print axioms threshold_size
#print axioms count_graph_iff
#print axioms threshold_ge_iff
#print axioms threshold_lt_iff
end Z2867
