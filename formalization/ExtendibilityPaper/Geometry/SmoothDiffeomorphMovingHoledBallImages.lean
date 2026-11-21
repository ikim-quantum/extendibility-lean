import ExtendibilityPaper.Geometry.SmoothHoledBall
import ExtendibilityPaper.Geometry.SmoothDiffeomorphTransportedLevel
import ExtendibilityPaper.Geometry.CompactSupportedFamilySeparation

/-!
# Exact source and boundary images for a moving holed ball

An ambient diffeomorphism fixed outside the outer open ball preserves the
outer closed ball and fixes its sphere pointwise. Transporting the hole's
defining function therefore transports exactly the actual product-defined
holed-ball source and boundary. No atlas or tameness hypothesis is needed.
-/

open Set Metric
open scoped Manifold ContDiff

namespace ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallImages

variable {P E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (H : P → E ≃ₘ[ℝ] E) (t : P) (c : E) (L : ℝ)
  (hfix : ∀ x, x ∉ ball c L → H t x = x)

include hfix in
theorem image_ball : H t '' ball c L = ball c L :=
  CompactSupportedFamilySeparation.image_ball_of_fixed (H t).toHomeomorph c L hfix

include hfix in
theorem fixed_on_sphere {x : E} (hx : x ∈ sphere c L) : H t x = x := by
  apply hfix x
  intro hb
  exact (ne_of_lt hb) hx

include hfix in
theorem image_sphere : H t '' sphere c L = sphere c L := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [fixed_on_sphere H t c L hfix hx]
  · intro hy
    exact ⟨y,hy,fixed_on_sphere H t c L hfix hy⟩

include hfix in
theorem image_closedBall : H t '' closedBall c L = closedBall c L := by
  calc
    H t '' closedBall c L = H t '' (ball c L ∪ sphere c L) := by rw [ball_union_sphere]
    _ = H t '' ball c L ∪ H t '' sphere c L := image_union _ _ _
    _ = ball c L ∪ sphere c L := by rw [image_ball H t c L hfix,image_sphere H t c L hfix]
    _ = closedBall c L := ball_union_sphere

variable (g : E → ℝ) (w : ℝ)

include hfix in
/-- Containment of the original hole derives containment of the actual moved hole. -/
theorem transportedHole_subset_ball (hhole : {z | g z ≤ w} ⊆ ball c L) :
    {z | SmoothDiffeomorphTransportedLevel.function H g t z ≤ w} ⊆ ball c L := by
  rw [SmoothDiffeomorphTransportedLevel.sublevel_eq_image]
  exact (image_mono hhole).trans (image_ball H t c L hfix).subset

include hfix in
/-- Literal image identity for the full product-defined holed-ball source. -/
theorem image_sublevel (hL : 0 < L) (hhole : {z | g z ≤ w} ⊆ ball c L) :
    H t '' {z | SmoothHoledBall.definingFunction g w c L z ≤ 0} =
      {z | SmoothHoledBall.definingFunction
        (SmoothDiffeomorphTransportedLevel.function H g t) w c L z ≤ 0} := by
  rw [SmoothHoledBall.sublevel_eq hL hhole,
    SmoothHoledBall.sublevel_eq hL (transportedHole_subset_ball H t c L hfix g w hhole),
    image_sdiff (f := (H t : E → E)) (H t).injective,
    image_closedBall H t c L hfix,
    ← SmoothDiffeomorphTransportedLevel.strictSublevel_eq_image H g t w]

include hfix in
/-- The complete inner-plus-outer boundary has the exact ambient image. -/
theorem image_zero_level (hL : 0 < L) :
    H t '' {z | SmoothHoledBall.definingFunction g w c L z = 0} =
      {z | SmoothHoledBall.definingFunction
        (SmoothDiffeomorphTransportedLevel.function H g t) w c L z = 0} := by
  rw [SmoothHoledBall.zero_level_eq hL,SmoothHoledBall.zero_level_eq hL,
    image_union,image_sphere H t c L hfix,
    ← SmoothDiffeomorphTransportedLevel.level_eq_image H g t w]

end ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallImages

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallImages.image_ball,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallImages.fixed_on_sphere,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallImages.image_sphere,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallImages.image_closedBall,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallImages.transportedHole_subset_ball,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallImages.image_sublevel,
      ``ExtendibilityPaper.Geometry.SmoothDiffeomorphMovingHoledBallImages.image_zero_level] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
