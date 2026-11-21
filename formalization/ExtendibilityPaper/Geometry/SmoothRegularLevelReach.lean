import ExtendibilityPaper.Geometry.RegularLevelLocalReach
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-!
# Quantitative reach and actual normal coordinates of a regular scalar level

A global Lipschitz bound `L` for the actual derivative and a positive lower
bound `m` on its norm give reach `m/(2L)` for the compact literal level.
The actual normalized-gradient offsets are injective on the open strip of
radius `m/(4L)`, where their distance is exactly the absolute normal height.
The normal is `2L/m`-Lipschitz on the level. All conclusions are derived from
the scalar function, including nearest-point normality; no tube, chord,
reach, or inverse certificate is supplied. Empty levels are allowed.
-/

noncomputable section
open Set Metric
open scoped InnerProductSpace ContDiff NNReal

namespace ExtendibilityPaper.Geometry.SmoothLevel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} {L : ℝ≥0} {m a : ℝ}

/-- Genuine reach of the literal compact regular level. -/
theorem hasReach_regularLevel (hf : ContDiff ℝ ∞ f)
    (hD : LipschitzWith L (fderiv ℝ f)) (hm : 0 < m) (hL : 0 < (L : ℝ))
    (hK : IsCompact {x | f x = a}) (hgrad : ∀ x, f x = a → m ≤ ‖fderiv ℝ f x‖) :
    HasReach {x | f x = a} (m/(2*(L : ℝ))) :=
  regularLevel_unique_nearest hf hD hm hL hK hgrad

/-- Injectivity is established for the actual ambient offset formula. -/
theorem regularLevel_normalOffset_injOn (hf : Differentiable ℝ f)
    (hD : LipschitzWith L (fderiv ℝ f)) (hm : 0 < m) (hL : 0 < (L : ℝ))
    (hgrad : ∀ x, f x = a → m ≤ ‖fderiv ℝ f x‖) :
    InjOn (fun p : E × ℝ => p.1+p.2 • normal f p.1)
      ({x | f x = a} ×ˢ Ioo (-(m/(4*(L : ℝ)))) (m/(4*(L : ℝ)))) :=
  regularLevelLocal_normalOffset_injOn hf hD.lipschitzOnWith convex_univ (subset_univ _)
    hm hL hgrad

/-- Subtype formulation, ready for the actual normal-tube and collar APIs. -/
theorem regularLevel_normalMap_injOn (hf : Differentiable ℝ f)
    (hD : LipschitzWith L (fderiv ℝ f)) (hm : 0 < m) (hL : 0 < (L : ℝ))
    (hgrad : ∀ x, f x = a → m ≤ ‖fderiv ℝ f x‖) :
    InjOn (NormalTube.normalMap (Subtype.val : {x : E // f x = a} → E)
      (fun x => normal f x.val))
      (univ ×ˢ Ioo (-(m/(4*(L : ℝ)))) (m/(4*(L : ℝ)))) :=
  regularLevelLocal_normalMap_injOn hf hD.lipschitzOnWith convex_univ (subset_univ _)
    hm hL hgrad

/-- Dimension-free Lipschitz control of the actual unit normal on the level. -/
theorem regularLevel_normal_lipschitz (hD : LipschitzWith L (fderiv ℝ f))
    (hm : 0 < m) (hgrad : ∀ x, f x = a → m ≤ ‖fderiv ℝ f x‖) :
    LipschitzOnWith ⟨2*(L : ℝ)/m, by positivity⟩ (normal f) {x | f x = a} :=
  lipschitzOnWith_normal hm hgrad hD.lipschitzOnWith

private theorem regularLevel_nearest_normal (hf : ContDiff ℝ ∞ f) (hm : 0 < m)
    (hgrad : ∀ x, f x = a → m ≤ ‖fderiv ℝ f x‖)
    (z : E) (x : {x : E // f x = a}) (hx : NormalTube.IsNearest Subtype.val z x) :
    ∃ t : ℝ, z = x.val+t • normal f x.val := by
  obtain ⟨t, ht, _⟩ := normal_direction_of_isNearest_level hf z x
    (hm.trans_le (hgrad x.val x.property)) hx
  exact ⟨t, ht⟩

/-- The normal parameter is the exact distance from the whole literal level. -/
theorem regularLevel_normalOffset_infDist (hf : ContDiff ℝ ∞ f)
    (hD : LipschitzWith L (fderiv ℝ f)) (hm : 0 < m) (hL : 0 < (L : ℝ))
    (hK : IsCompact {x | f x = a}) (hgrad : ∀ x, f x = a → m ≤ ‖fderiv ℝ f x‖)
    {x : E} (hx : f x = a) (t : ℝ) (ht : |t| < m/(4*(L : ℝ))) :
    infDist (x+t • normal f x) {y | f y = a} = |t| := by
  let : CompactSpace {y : E // f y = a} := isCompact_iff_compactSpace.mp hK
  simpa only [Subtype.range_coe_subtype, NormalTube.normalMap] using
    NormalTube.normalMap_infDist
      (Subtype.val : {y : E // f y = a} → E) (fun y => normal f y.val)
      continuous_subtype_val
      (fun y => norm_normal f (hm.trans_le (hgrad y.val y.property)))
      (regularLevel_normalMap_injOn (hf.differentiable (by simp)) hD hm hL hgrad)
      (regularLevel_nearest_normal hf hm hgrad) ⟨x, hx⟩ t ht

/-- The original normal foot actually minimizes distance to the whole level. -/
theorem regularLevel_normalOffset_isNearest (hf : ContDiff ℝ ∞ f)
    (hD : LipschitzWith L (fderiv ℝ f)) (hm : 0 < m) (hL : 0 < (L : ℝ))
    (hK : IsCompact {x | f x = a}) (hgrad : ∀ x, f x = a → m ≤ ‖fderiv ℝ f x‖)
    {x : E} (hx : f x = a) (t : ℝ) (ht : |t| < m/(4*(L : ℝ))) :
    ∀ y, f y = a → dist (x+t • normal f x) x ≤ dist (x+t • normal f x) y := by
  intro y hy
  have he : dist (x+t • normal f x) x = |t| := by
    simp only [dist_eq_norm, add_sub_cancel_left, norm_smul,
      norm_normal f (hm.trans_le (hgrad x hx)), mul_one, Real.norm_eq_abs]
  rw [he, ← regularLevel_normalOffset_infDist hf hD hm hL hK hgrad hx t ht]
  exact infDist_le_dist_of_mem hy

/-- Uniqueness of a minimizing normal foot does not require compactness. -/
theorem regularLevel_normalOffset_nearest_unique (hf : ContDiff ℝ ∞ f)
    (hD : LipschitzWith L (fderiv ℝ f)) (hm : 0 < m) (hL : 0 < (L : ℝ))
    (hgrad : ∀ x, f x = a → m ≤ ‖fderiv ℝ f x‖)
    {x : E} (hx : f x = a) (t : ℝ) (ht : |t| < m/(4*(L : ℝ)))
    {y : E} (hy : f y = a)
    (hmin : ∀ z, f z = a → dist (x+t • normal f x) y ≤ dist (x+t • normal f x) z) : y = x := by
  have he := NormalTube.normalMap_nearest_unique
    (Subtype.val : {y : E // f y = a} → E) (fun y => normal f y.val)
    (fun y => norm_normal f (hm.trans_le (hgrad y.val y.property)))
    (regularLevel_normalMap_injOn (hf.differentiable (by simp)) hD hm hL hgrad)
    (regularLevel_nearest_normal hf hm hgrad) ⟨x, hx⟩ t ht ⟨y, hy⟩
    (fun z => hmin z.val z.property)
  exact congrArg Subtype.val he

/-- Compact regular levels have the exact normal-strip image at every radius.
Injectivity is needed only for uniqueness, not this equality of sets. -/
theorem image_regularLevel_normalOffset_eq_thickening (hf : ContDiff ℝ ∞ f)
    (hm : 0 < m) (hK : IsCompact {x | f x = a})
    (hgrad : ∀ x, f x = a → m ≤ ‖fderiv ℝ f x‖) (r : ℝ) :
    (fun p : E × ℝ => p.1+p.2 • normal f p.1) ''
      ({x | f x = a} ×ˢ Ioo (-r) r) = thickening r {x | f x = a} := by
  let : CompactSpace {y : E // f y = a} := isCompact_iff_compactSpace.mp hK
  have he := NormalTube.image_normalStrip_eq_thickening
    (Subtype.val : {y : E // f y = a} → E) (fun y => normal f y.val)
    continuous_subtype_val r
    (fun y => norm_normal f (hm.trans_le (hgrad y.val y.property)))
    (regularLevel_nearest_normal hf hm hgrad)
  rw [Subtype.range_coe_subtype] at he
  rw [← he]
  ext z
  constructor
  · rintro ⟨⟨x,t⟩, ⟨hx,ht⟩, heq⟩
    exact ⟨(⟨x,hx⟩,t), ⟨mem_univ _,ht⟩, heq⟩
  · rintro ⟨⟨x,t⟩, ⟨_,ht⟩, heq⟩
    exact ⟨(x.val,t), ⟨x.property,ht⟩, heq⟩

/-- Unique actual coordinates throughout the quantitative metric tube. -/
theorem existsUnique_regularLevel_normal_coordinates (hf : ContDiff ℝ ∞ f)
    (hD : LipschitzWith L (fderiv ℝ f)) (hm : 0 < m) (hL : 0 < (L : ℝ))
    (hK : IsCompact {x | f x = a}) (hgrad : ∀ x, f x = a → m ≤ ‖fderiv ℝ f x‖)
    (z : E) (hz : z ∈ thickening (m/(4*(L : ℝ))) {x | f x = a}) :
    ∃! p : E × ℝ, p ∈ {x | f x = a} ×ˢ Ioo (-(m/(4*(L : ℝ)))) (m/(4*(L : ℝ))) ∧
      p.1+p.2 • normal f p.1 = z := by
  rw [← image_regularLevel_normalOffset_eq_thickening hf hm hK hgrad] at hz
  obtain ⟨p,hp,he⟩ := hz
  refine ⟨p, ⟨hp,he⟩, ?_⟩
  intro q hq
  exact regularLevel_normalOffset_injOn (hf.differentiable (by simp)) hD hm hL hgrad
    hq.1 hp (hq.2.trans he.symm)

end ExtendibilityPaper.Geometry.SmoothLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothLevel.hasReach_regularLevel,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regularLevel_normalOffset_injOn,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regularLevel_normalMap_injOn,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regularLevel_normal_lipschitz,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regularLevel_normalOffset_infDist,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regularLevel_normalOffset_isNearest,
      ``ExtendibilityPaper.Geometry.SmoothLevel.regularLevel_normalOffset_nearest_unique,
      ``ExtendibilityPaper.Geometry.SmoothLevel.image_regularLevel_normalOffset_eq_thickening,
      ``ExtendibilityPaper.Geometry.SmoothLevel.existsUnique_regularLevel_normal_coordinates] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
