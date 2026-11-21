import ExtendibilityPaper.Geometry.SmoothDiskReadoutEmbeddings
import ExtendibilityPaper.Geometry.SmoothDiskOuterBall
import ExtendibilityPaper.Geometry.NeighborhoodComplementMargin

/-!
# Concrete outer balls and buffered native readouts

The round outer region is constructed from the raw disk. The quarter-scale
native doubled source is compact with a locally injective physical map; the
half-scale readout pieces are actual closed embeddings into it. Metric buffer
inclusions are stated inside the fixed outer region, without identifying an
ambient buffer with a yet-to-be-constructed smooth source collar.
-/

noncomputable section
open Set Metric Topology

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- A genuine outer round ball, with arbitrary collar margin, supplies the
compact native source and both half-scale readout embeddings. The radius is
chosen rather than assumed, and the buffer covers the full BCDE support. -/
theorem exists_round_double_source {a depth : ℝ} (ha : 0 < a) (hdepth : 0 ≤ depth) :
    ∃ R : ℝ, 0 < R ∧ depth < R ∧
      thickening a (F.configuration i a).support ⊆ ball F.outerBallCenter (R-depth) ∧
      let X₀ := closedBall F.outerBallCenter R
      (F.configuration i a).support ⊆ X₀ ∧
      (F.outerShell X₀ (a/4)).Nonempty ∧
      CompactSpace (F.DoubleSource i X₀ (a/4)) ∧
      IsLocallyInjective (F.doublePhysical i X₀ (a/4)) ∧
      IsClosedEmbedding (F.leftReadout i X₀ (show a/4 ≤ a/2 by linarith)) ∧
      IsClosedEmbedding (F.rightReadout i X₀ (show a/4 ≤ a/2 by linarith)) := by
  obtain ⟨R,hR,hdR,hcover,hsphere,hne,hcompact⟩ :=
    F.exists_outerBall_with_margin (a := 2*a) (by positivity) hdepth
  have hsupport : (F.configuration i a).support = thickening a F.image :=
    F.configuration_support_eq_thickening i ha
  have hbuffer : thickening a (F.configuration i a).support = thickening (2*a) F.image := by
    rw [hsupport, thickening_thickening ha ha]
    congr 1
    ring
  have hX : (F.configuration i a).support ⊆ closedBall F.outerBallCenter R := by
    rw [hsupport]
    intro x hx
    have hb := hcover (thickening_mono (show a ≤ 2*a by linarith) _ hx)
    exact (show dist x F.outerBallCenter < R-depth from hb).le.trans (by linarith)
  have hG : (F.outerShell (closedBall F.outerBallCenter R) (a/4)).Nonempty := by
    apply hne.mono
    exact sdiff_subset_sdiff (Subset.refl _)
      (thickening_mono (show a/4 ≤ 2*a by linarith) _)
  refine ⟨R,hR,hdR,?_,hX,hG,?_,?_,?_,?_⟩
  · rwa [hbuffer]
  · exact F.compactSpace_doubleSource i _ _ (isCompact_closedBall _ _)
  · exact F.doublePhysical_isLocallyInjective i _ _ (by positivity) isClosed_closedBall hG
  · exact F.leftReadout_isClosedEmbedding i _ _ (isCompact_closedBall _ _)
  · exact F.rightReadout_isClosedEmbedding i _ _ (isCompact_closedBall _ _)

/-- The full closed buffer of the first readout avoids the smaller patch
neighborhood, including the endpoints of the allowed margin. -/
theorem upperComplement_buffer_avoids {X₀ : Set (Ambient d)} (hX : IsCompact X₀)
    {a r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hscale : 8*r₁ ≤ a) :
    cthickening (2*r₁) (F.upperComplement i X₀ (a/2)) ⊆
      (thickening (a/4) (F.upperPatch i))ᶜ :=
  NeighborhoodComplement.cthickening_two_mul_subset_compl_quarter
    (F.isCompact_upperComplement i X₀ (a/2) hX) (fun _ hx => hx.2) hr₁ hscale

theorem lowerComplement_buffer_avoids {X₀ : Set (Ambient d)} (hX : IsCompact X₀)
    {a r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hscale : 8*r₁ ≤ a) :
    cthickening (2*r₁) (F.lowerComplement i X₀ (a/2)) ⊆
      (thickening (a/4) (F.lowerPatch i))ᶜ :=
  NeighborhoodComplement.cthickening_two_mul_subset_compl_quarter
    (F.isCompact_lowerComplement i X₀ (a/2) hX) (fun _ hx => hx.2) hr₁ hscale

/-- Restricting the ambient buffer to the fixed outer region puts it
inside the native first piece. This is a literal set inclusion. -/
theorem upperComplement_buffer_inter_subset {X₀ : Set (Ambient d)} (hX : IsCompact X₀)
    {a r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hscale : 8*r₁ ≤ a) :
    X₀ ∩ cthickening (2*r₁) (F.upperComplement i X₀ (a/2)) ⊆
      F.upperComplement i X₀ (a/4) := by
  intro x hx
  exact ⟨hx.1,F.upperComplement_buffer_avoids i hX hr₁ hscale hx.2⟩

theorem lowerComplement_buffer_inter_subset {X₀ : Set (Ambient d)} (hX : IsCompact X₀)
    {a r₁ : ℝ} (hr₁ : 0 ≤ r₁) (hscale : 8*r₁ ≤ a) :
    X₀ ∩ cthickening (2*r₁) (F.lowerComplement i X₀ (a/2)) ⊆
      F.lowerComplement i X₀ (a/4) := by
  intro x hx
  exact ⟨hx.1,F.lowerComplement_buffer_avoids i hX hr₁ hscale hx.2⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_round_double_source,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperComplement_buffer_avoids,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerComplement_buffer_avoids,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.upperComplement_buffer_inter_subset,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.lowerComplement_buffer_inter_subset] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
