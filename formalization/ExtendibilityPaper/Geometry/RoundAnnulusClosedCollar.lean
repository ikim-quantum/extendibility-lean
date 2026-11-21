import ExtendibilityPaper.Geometry.RoundAnnulusRegions

/-! The full closed outer normal collar, retaining its endpoint.
Its physical formula is independent of the annulus thickness. -/

noncomputable section
open Set Topology
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.RoundAnnulus

variable (d : ℕ) [NeZero d]

def outerClosedCollar (w k : ℝ) (hw : 0 < w) (hkw : k ≤ w)
    (p : RoundBall.Boundary d × Icc (0:ℝ) k) : Source d :=
  (p.1,⟨p.2.val/w,div_nonneg p.2.property.1 hw.le,
    (div_le_one hw).mpr (p.2.property.2.trans hkw)⟩)

theorem continuous_outerClosedCollar (w k : ℝ) (hw : 0 < w) (hkw : k ≤ w) :
    Continuous (outerClosedCollar d w k hw hkw) :=
  continuous_fst.prodMk (((continuous_subtype_val.comp continuous_snd).div_const w).subtype_mk _)

theorem outerClosedCollar_injective (w k : ℝ) (hw : 0 < w) (hkw : k ≤ w) :
    Function.Injective (outerClosedCollar d w k hw hkw) := by
  intro p q he
  apply Prod.ext
  · have hh := congrArg Prod.fst he
    exact hh
  · apply Subtype.ext
    have ht := congrArg (fun p : Source d => p.2.val) he
    exact (div_left_inj' hw.ne').mp ht

theorem isEmbedding_outerClosedCollar (w k : ℝ) (hw : 0 < w) (hkw : k ≤ w) :
    Topology.IsEmbedding (outerClosedCollar d w k hw hkw) :=
  ((continuous_outerClosedCollar d w k hw hkw).isClosedEmbedding
    (outerClosedCollar_injective d w k hw hkw)).isEmbedding

theorem contMDiff_outerClosedCollar (w k : ℝ) [Fact (0 < k)]
    (hw : 0 < w) (hkw : k ≤ w) :
    ContMDiff ((𝓡 (d-1)).prod (𝓡∂ 1)) ((𝓡 (d-1)).prod (𝓡∂ 1)) ∞
      (outerClosedCollar d w k hw hkw) := by
  apply contMDiff_fst.prodMk
  apply contMDiff_iff_comp_subtypeVal_Icc.mpr
  refine ⟨(continuous_outerClosedCollar d w k hw hkw).snd,?_⟩
  exact (contMDiff_subtypeVal_Icc.comp contMDiff_snd).div_const w

@[simp] theorem outerClosedCollar_zero (w k : ℝ) (hw : 0 < w) (hk : 0 ≤ k)
    (hkw : k ≤ w) (n : RoundBall.Boundary d) :
    outerClosedCollar d w k hw hkw (n,⟨0,le_rfl,hk⟩) = outerInclusion d n := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact zero_div w

/-- The exact normal formula holds at every closed endpoint, including k. -/
theorem physicalMap_outerClosedCollar (center : Ambient d) (L w k : ℝ)
    (hw : 0 < w) (hkw : k ≤ w) (p : RoundBall.Boundary d × Icc (0:ℝ) k) :
    physicalMap d center L w (outerClosedCollar d w k hw hkw p) =
      center+(L-p.2.val) • (p.1 : Ambient d) := by
  change center+(L-w*(p.2.val/w)) • (p.1 : Ambient d) = _
  rw [mul_div_cancel₀ _ hw.ne']

theorem outerClosedCollar_range (w k : ℝ) (hw : 0 < w) (hkw : k ≤ w) :
    range (outerClosedCollar d w k hw hkw) = outerStrip d w k := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    change w*(q.2.val/w) ≤ k
    rw [mul_div_cancel₀ _ hw.ne']
    exact q.2.property.2
  · intro hp
    let t : Icc (0:ℝ) k := ⟨w*p.2.val,mul_nonneg hw.le p.2.property.1,hp⟩
    refine ⟨(p.1,t),?_⟩
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact mul_div_cancel_left₀ p.2.val hw.ne'

theorem physicalMap_outerClosedCollar_range (center : Ambient d) (L w k : ℝ)
    (hw : 0 < w) (hwL : w < L) (hk : 0 ≤ k) (hkw : k ≤ w) :
    range (physicalMap d center L w ∘ outerClosedCollar d w k hw hkw) = shell d center L k := by
  rw [range_comp,outerClosedCollar_range]
  exact physicalMap_image_outerStrip d center L w k hw hwL hk hkw

/-- Varying the annulus thickness leaves every point of the common full
outer closed collar fixed in physical space. -/
theorem physicalMap_outerClosedCollar_stationary (center : Ambient d) (L w w' k : ℝ)
    (hw : 0 < w) (hw' : 0 < w') (hkw : k ≤ w) (hkw' : k ≤ w')
    (p : RoundBall.Boundary d × Icc (0:ℝ) k) :
    physicalMap d center L w (outerClosedCollar d w k hw hkw p) =
      physicalMap d center L w' (outerClosedCollar d w' k hw' hkw' p) := by
  rw [physicalMap_outerClosedCollar,physicalMap_outerClosedCollar]

end ExtendibilityPaper.Geometry.RoundAnnulus

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.RoundAnnulus.isEmbedding_outerClosedCollar,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.contMDiff_outerClosedCollar,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.physicalMap_outerClosedCollar,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.physicalMap_outerClosedCollar_range,
      ``ExtendibilityPaper.Geometry.RoundAnnulus.physicalMap_outerClosedCollar_stationary] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
