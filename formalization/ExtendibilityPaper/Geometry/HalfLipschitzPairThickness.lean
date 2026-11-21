import ExtendibilityPaper.Geometry.HalfLipschitzPair

/-! Literal thickness reduction keeps the original arbitrary hemisphere pair. -/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair
variable {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R)

theorem configuration_stronger {b a : ℝ} (hba : b≤a) :
    Configuration.Stronger (p.configuration b) (p.configuration a) := by
  apply Configuration.fromRegions_stronger (thickening_mono hba _) (thickening_mono hba _)
  · exact sdiff_subset
  · exact fun _ hx => Or.inl (Or.inl hx)

def cappedThickness (a : ℝ) : ℝ := min a p.scale

theorem cappedThickness_pos {a : ℝ} (ha : 0<a) : 0<p.cappedThickness a :=
  lt_min ha p.scale_pos

theorem cappedThickness_le_scale (a : ℝ) : p.cappedThickness a≤p.scale := min_le_right _ _

theorem cappedThickness_le_original (a : ℝ) : p.cappedThickness a≤a := min_le_left _ _

theorem third_le_cappedThickness {a : ℝ} (ha : 0≤a) (haR : a≤R/2) :
    a/3≤p.cappedThickness a := by
  apply le_min
  · linarith
  · change a/3≤R/6
    linarith

end ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.configuration_stronger,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.cappedThickness_pos,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.cappedThickness_le_scale,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.cappedThickness_le_original,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.third_le_cappedThickness] do
    for ax in ←Lean.collectAxioms decl do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
