import ExtendibilityPaper.SectionNine.BridgeCapInteriorPlacement

/-! Position the two material holes before rounding the attachment. Their
placements work simultaneously for all roundings supported in the seam bands. -/
noncomputable section
open Set Function Metric Topology
open scoped Manifold ContDiff unitInterval
namespace ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
open ExtendibilityPaper.Geometry
variable {m : ℕ}
local notation "E" => Ambient m
local notation "V" => Ambient (m+1)
local notation "P" => ℝ × E

private theorem patch_sign (i : Bool) {p : P} (hp : p∈distalCapPatch (portSign i)) :
    if i then 0<p.1 else p.1<0 := by
  have h := hp.2
  cases i <;> simp [portSign] at h ⊢ <;> nlinarith [sq_nonneg ‖p.2‖,sq_nonneg p.1]

theorem distalCapPatch_disjoint :
    Disjoint (distalCapPatch (m:=m) (portSign false)) (distalCapPatch (portSign true)) :=
  disjoint_left.mpr fun p h k => (show p.1 < 0 from patch_sign false h).not_gt
    (show 0 < p.1 from patch_sign true k)

/-- Only the support of the rounding is used for containment of the holes. -/
theorem distalCapPatch_inside (Ω : Set P)
    (outside : ∀ t x, 1/4≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m)) (i : Bool) :
    distalCapPatch (portSign i) ⊆ interior Ω := by
  apply interior_maximal _ (distalCapPatch_isOpen _)
  intro p hp
  have far := hp.1
  apply (outside p.1 p.2 (by linarith [le_abs_self (|p.1|-3)])).mpr
  right
  have h := hp.2.le
  have s := patch_sign i hp
  cases i
  · change p.1<0 at s
    change (|p.1|-3)^2+‖p.2‖^2≤1
    simp only [abs_of_neg s]
    change (p.1-3*(-1))^2+‖p.2‖^2≤1 at h
    linarith only [show (-p.1-3)^2=(p.1-3*(-1))^2 by ring,h]
  · change 0<p.1 at s
    change (|p.1|-3)^2+‖p.2‖^2≤1
    simpa [portSign,abs_of_pos s] using h

/-- The quotient is placed with exact collar coordinates. Its two specified
compact holes are disjoint and lie in the interior of every subsequent
rounding with the stated support. -/
theorem realize_attachment_with_holes [NeZero m]
    (f : Bool → RoundBall.Source m → RoundBall.Boundary (m+1))
    (a : Bool → OpenPartialHomeomorph P V)
    (ca : ∀ i, {0} ×ˢ closedBall (0:E) 1 ⊆ (a i).source)
    (sa : ∀ i, ContDiffOn ℝ ∞ (a i) (a i).source)
    (sia : ∀ i, ContDiffOn ℝ ∞ (a i).symm (a i).target)
    (side : ∀ i p, p∈(a i).source → (‖a i p‖<1 ↔ 0<p.1))
    (labels : ∀ i (x : RoundBall.Source m), a i (0,x.val)=(f i x).val)
    (K : Bool → Set V) (compactK : ∀ i, IsCompact (K i)) (inside : ∀ i, K i⊆ball 0 1) :
    ∃ (H : Body f ≃ₜ handleBody m) (A : Bool → V ≃ₘ[ℝ] P) (W : Bool → Set P),
      (∀ i, IsOpen (W i) ∧ {0} ×ˢ closedBall (0:E) 1 ⊆ W i ∧ W i ⊆ (a i).source) ∧
      (∀ i p, p∈W i → A i (a i p)=physicalHandle (portSign i*(1+p.1),p.2)) ∧
      (∀ i (x : RoundBall.Source (m+1)), (H (Quot.mk _ (endPiece i x))).val=A i x.val) ∧
      (∀ p : unitInterval × RoundBall.Source m,
        (H (Quot.mk _ (handlePiece p))).val=physicalHandle (handleCoords p)) ∧
      Disjoint (A false '' K false) (A true '' K true) ∧
      ∀ Ω : Set P, (∀ t x, 1/4≤abs (|t|-3) → ((t,x)∈Ω ↔ (t,x)∈handleBody m)) →
        ∀ i, A i '' K i ⊆ interior Ω := by
  have one (i : Bool) : |portSign i|=1 := by cases i <;> norm_num [portSign]
  choose A W op cover src cap placed away using fun i =>
    place_collar_with_interior_hole (a i) (ca i) (sa i) (sia i) (side i)
      (portSign i) (one i) (compactK i) (inside i)
  have ports (i : Bool) (x : RoundBall.Source m) :
      A i (f i x).val=physicalHandle (portSign i,x.val) := by
    rw [←labels]
    simpa using placed i (0,x.val) (cover i ⟨rfl,x.property⟩)
  obtain ⟨H,ends,tube⟩ := realize_placed_attachment f A cap ports
  exact ⟨H,A,W,fun i => ⟨op i,cover i,src i⟩,placed,ends,tube,
    distalCapPatch_disjoint.mono (away false) (away true),
    fun Ω outside i => (away i).trans (distalCapPatch_inside Ω outside i)⟩

end ExtendibilityPaper.SectionNine.BridgeSpine.CapHandle
