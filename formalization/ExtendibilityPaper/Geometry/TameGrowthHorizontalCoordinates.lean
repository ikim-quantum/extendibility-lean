import ExtendibilityPaper.Geometry.TameGrowthLocalGraph
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# Canonical horizontal coordinates for every boundary patch

The orthogonal complement of the unit normal is isometric to the fixed
Euclidean space of dimension `d - 1`. This identifies all locally built
microscopic recipes with one common horizontal model. The zero-dimensional
case is retained explicitly.
-/

noncomputable section

namespace ExtendibilityPaper.Geometry

/-- An actual linear isometry to the fixed horizontal Euclidean model. -/
def normalHyperplaneCoordinates {d : ℕ} (n : Ambient d) (hn : ‖n‖ = 1) :
    normalHyperplane n ≃ₗᵢ[ℝ] Ambient (d-1) :=
  ((stdOrthonormalBasis ℝ (normalHyperplane n)).reindex
    (finCongr (finrank_normalHyperplane n hn))).repr

/-- In dimension one the horizontal model is a point, so no equator is assumed. -/
theorem normalHyperplane_subsingleton (n : Ambient 1) (hn : ‖n‖ = 1) :
    Subsingleton (normalHyperplane n) := by
  apply (Module.finrank_zero_iff (R := ℝ)).mp
  rw [finrank_normalHyperplane n hn]

/-- A unit equator exists exactly in the positive horizontal dimensions
used by the higher-dimensional standard recipes. -/
theorem exists_unit_normalHyperplane {d : ℕ} (hd : 2 ≤ d)
    (n : Ambient d) (hn : ‖n‖ = 1) : ∃ v : normalHyperplane n, ‖v‖ = 1 := by
  let : Nonempty (Fin (d-1)) := ⟨⟨0,by omega⟩⟩
  let : Nontrivial (normalHyperplane n) :=
    (normalHyperplaneCoordinates n hn).symm.injective.nontrivial
  exact exists_norm_eq (normalHyperplane n) (by norm_num)

end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.normalHyperplaneCoordinates,
      ``ExtendibilityPaper.Geometry.normalHyperplane_subsingleton,
      ``ExtendibilityPaper.Geometry.exists_unit_normalHyperplane] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
