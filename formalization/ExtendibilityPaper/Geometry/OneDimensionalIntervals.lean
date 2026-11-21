import ExtendibilityPaper.Geometry.OneDimensionalCoordinates

/-! Exact support, input and output intervals, including their endpoints. -/
noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.MicroRecipe.OneDimensional

theorem interval_union {l u a : ℝ} (hlu : l < u) (ha : 0 < a) :
    (Ioo l u ∪ Ioo (l-a) (l+a)) ∪ Ioo (u-a) (u+a) = Ioo (l-a) (u+a) := by
  ext x
  simp only [mem_union, mem_Ioo]
  constructor
  · rintro ((h | h) | h) <;> constructor <;> linarith [h.1,h.2]
  · intro h
    by_cases hxl : x < l+a
    · exact Or.inl (Or.inr ⟨h.1,hxl⟩)
    · by_cases hxu : u-a < x
      · exact Or.inr ⟨hxu,h.2⟩
      · exact Or.inl (Or.inl ⟨by linarith,by linarith⟩)

theorem interval_sdiff {l u a : ℝ} (_hlu : l < u) (ha : 0 < a) :
    Ioo (l-a) (u+a) \ Ioo (u-a) (u+a) = Ioc (l-a) (u-a) := by
  ext x
  simp only [mem_sdiff,mem_Ioo,mem_Ioc]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h.1,le_of_not_gt (fun h' => hn ⟨h',h.2⟩)⟩
  · intro h
    exact ⟨⟨h.1,by linarith [h.2]⟩,fun h' => (not_lt_of_ge h.2) h'.1⟩

theorem line_image_Ioo (c n : Ambient 1) (hn : ‖n‖ = 1) (t a : ℝ) :
    line c n hn '' Ioo (t-a) (t+a) = ball (line c n hn t) a := by
  rw [← Real.ball_eq_Ioo]
  exact line_image_ball c n hn t a

theorem recipe_input (c n : Ambient 1) (hn : ‖n‖ = 1) (l u a R : ℝ)
    (hlu : l < u) (ha : 0 < a) (hgap : u-l+a ≤ R) :
    (recipe c n hn l u a R hlu ha hgap).configuration.input =
      line c n hn '' Ioo (l-a) (l+a) := by
  rw [StandardPointNearIdentityRecipe.configuration_input,
    StandardPointNearIdentityRecipe.lowerSheet_eq_singleton, thickening_singleton]
  exact (line_image_Ioo c n hn l a).symm

theorem recipe_discardedSide (c n : Ambient 1) (hn : ‖n‖ = 1) (l u a R : ℝ)
    (hlu : l < u) (ha : 0 < a) (hgap : u-l+a ≤ R) :
    (recipe c n hn l u a R hlu ha hgap).configuration.discardedSide =
      line c n hn '' Ioo (u-a) (u+a) := by
  rw [StandardPointNearIdentityRecipe.configuration_discardedSide,
    StandardPointNearIdentityRecipe.upperSheet_eq_singleton, thickening_singleton]
  exact (line_image_Ioo c n hn u a).symm

theorem recipe_support (c n : Ambient 1) (hn : ‖n‖ = 1) (l u a R : ℝ)
    (hlu : l < u) (ha : 0 < a) (hgap : u-l+a ≤ R) :
    (recipe c n hn l u a R hlu ha hgap).configuration.support =
      line c n hn '' Ioo (l-a) (u+a) := by
  change ((recipe c n hn l u a R hlu ha hgap).lens.configurationOfMap _ a).support = _
  rw [GraphLens.configurationOfMap_support]
  change ((recipe c n hn l u a R hlu ha hgap).interior ∪
    thickening a (recipe c n hn l u a R hlu ha hgap).lowerSheet) ∪
      thickening a (recipe c n hn l u a R hlu ha hgap).upperSheet = _
  rw [recipe_interior, StandardPointNearIdentityRecipe.lowerSheet_eq_singleton,
    StandardPointNearIdentityRecipe.upperSheet_eq_singleton, thickening_singleton,
    thickening_singleton]
  change (line c n hn '' Ioo l u ∪ ball (line c n hn l) a) ∪
    ball (line c n hn u) a = _
  rw [← line_image_Ioo, ← line_image_Ioo, ← image_union, ← image_union,
    interval_union hlu ha]

theorem recipe_output (c n : Ambient 1) (hn : ‖n‖ = 1) (l u a R : ℝ)
    (hlu : l < u) (ha : 0 < a) (hgap : u-l+a ≤ R) :
    (recipe c n hn l u a R hlu ha hgap).configuration.output =
      line c n hn '' Ioc (l-a) (u-a) := by
  rw [Configuration.output_eq_support_sdiff_discardedSide, recipe_support,
    recipe_discardedSide, ← image_sdiff (line c n hn).injective, interval_sdiff hlu ha]

end ExtendibilityPaper.Geometry.MicroRecipe.OneDimensional

namespace ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe
open OneDimensional
variable {a R : ℝ} (p : StandardPointNearIdentityRecipe (Ambient 0) (Ambient 1) a R)

theorem configuration_input_interval :
    p.configuration.input = p.lineCoordinates '' Ioo (-a) a := by
  rw [p.configuration_input,p.lowerSheet_eq_singleton,thickening_singleton,
    ← p.lineCoordinates_zero]
  simpa only [zero_sub,zero_add,lineCoordinates] using
    (line_image_Ioo p.lowerEndpoint p.direction p.direction_norm 0 a).symm

theorem configuration_discardedSide_interval :
    p.configuration.discardedSide =
      p.lineCoordinates '' Ioo (p.endpointGap-a) (p.endpointGap+a) := by
  rw [p.configuration_discardedSide,p.upperSheet_eq_singleton,thickening_singleton,
    ← p.lineCoordinates_gap]
  exact (line_image_Ioo p.lowerEndpoint p.direction p.direction_norm p.endpointGap a).symm

theorem configuration_support_interval :
    p.configuration.support = p.lineCoordinates '' Ioo (-a) (p.endpointGap+a) := by
  change (p.lens.configurationOfMap _ a).support = _
  rw [GraphLens.configurationOfMap_support]
  change (p.interior ∪ thickening a p.lowerSheet) ∪ thickening a p.upperSheet = _
  rw [p.interior_eq_lineCoordinates,p.lowerSheet_eq_singleton,p.upperSheet_eq_singleton,
    thickening_singleton,thickening_singleton,← p.lineCoordinates_zero,← p.lineCoordinates_gap]
  change (line p.lowerEndpoint p.direction p.direction_norm '' Ioo 0 p.endpointGap ∪
    ball (line p.lowerEndpoint p.direction p.direction_norm 0) a) ∪
      ball (line p.lowerEndpoint p.direction p.direction_norm p.endpointGap) a = _
  rw [← line_image_Ioo, ← line_image_Ioo, ← image_union, ← image_union,
    interval_union p.endpointGap_pos p.thickness_pos]
  simp only [zero_sub]
  rfl

theorem configuration_output_interval :
    p.configuration.output = p.lineCoordinates '' Ioc (-a) (p.endpointGap-a) := by
  rw [Configuration.output_eq_support_sdiff_discardedSide,
    p.configuration_support_interval,p.configuration_discardedSide_interval,
    ← image_sdiff p.lineCoordinates.injective]
  have h := interval_sdiff p.endpointGap_pos p.thickness_pos
  simpa only [zero_sub] using congrArg (fun s => p.lineCoordinates '' s) h

end ExtendibilityPaper.Geometry.MicroRecipe.StandardPointNearIdentityRecipe
