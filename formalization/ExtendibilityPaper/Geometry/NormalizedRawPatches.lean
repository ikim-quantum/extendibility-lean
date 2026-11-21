import ExtendibilityPaper.Geometry.NormalizedReplacementPatchInclusions

/-! The original marked sphere patches are exactly the literal raw sheet
images. In particular, the boundary convention is the original closed disk
on each hemisphere, including their common equator. -/
noncomputable section
open Set Metric
namespace ExtendibilityPaper.Geometry
namespace MicroRecipe
variable {E : Type*} [NormedAddCommGroup E] {Y : Type*}

theorem gluedDiskSphereMap_image_lower (f g : E → Y) :
    gluedDiskSphereMap f g '' lowerHemisphere = f '' closedBall (0:E) 1 := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨p.val.fst,mem_closedBall_zero_iff.mpr (sphere_fst_norm_le p),?_⟩
    exact (ite_eq_left hp).symm
  · rintro ⟨x,hx,rfl⟩
    refine ⟨lowerSpherePoint x (mem_closedBall_zero_iff.mp hx),?_,
      gluedDiskSphereMap_lowerSpherePoint f g x _⟩
    exact neg_nonpos.mpr (Real.sqrt_nonneg _)

theorem gluedDiskSphereMap_image_upper (f g : E → Y)
    (hfg : EqOn f g (sphere (0:E) 1)) :
    gluedDiskSphereMap f g '' upperHemisphere = g '' closedBall (0:E) 1 := by
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    refine ⟨p.val.fst,mem_closedBall_zero_iff.mpr (sphere_fst_norm_le p),?_⟩
    unfold gluedDiskSphereMap
    split_ifs with hn
    · exact (hfg (mem_sphere_zero_iff_norm.mpr
        ((sphere_fst_norm_eq_one_iff p).mpr (le_antisymm hn hp)))).symm
    · rfl
  · rintro ⟨x,hx,rfl⟩
    refine ⟨upperSpherePoint x (mem_closedBall_zero_iff.mp hx),?_,
      gluedDiskSphereMap_upperSpherePoint f g (fun x hx =>
        hfg (mem_sphere_zero_iff_norm.mpr hx)) x _⟩
    exact Real.sqrt_nonneg _
end MicroRecipe

namespace NormalizedSmoothReplacement
open MicroRecipe SmoothedRoundedLens
variable (d : ℕ) (f g : Ambient d → Ambient d × ℝ)

theorem rawLowerPatch_eq_sheet : rawLowerPatch d f g =
    ambientEquiv d '' (WithLp.toLp 2 '' (f '' closedBall (0:Ambient d) 1)) := by
  change ((ambientEquiv d) ∘ WithLp.toLp 2 ∘ gluedDiskSphereMap f g ∘
    CanonicalAmbientSplit.boundaryHomeomorph d) '' _ = _
  rw [Set.image_comp,Set.image_comp,Set.image_comp,
    CanonicalAmbientSplit.boundaryHomeomorph_lower,gluedDiskSphereMap_image_lower]

theorem rawUpperPatch_eq_sheet (hfg : EqOn f g (sphere (0:Ambient d) 1)) :
    rawUpperPatch d f g =
      ambientEquiv d '' (WithLp.toLp 2 '' (g '' closedBall (0:Ambient d) 1)) := by
  change ((ambientEquiv d) ∘ WithLp.toLp 2 ∘ gluedDiskSphereMap f g ∘
    CanonicalAmbientSplit.boundaryHomeomorph d) '' _ = _
  rw [Set.image_comp,Set.image_comp,Set.image_comp,
    CanonicalAmbientSplit.boundaryHomeomorph_upper,gluedDiskSphereMap_image_upper f g hfg]

theorem rawPatches_union (hfg : EqOn f g (sphere (0:Ambient d) 1)) :
    rawLowerPatch d f g ∪ rawUpperPatch d f g =
      ambientEquiv d '' (WithLp.toLp 2 ''
        (f '' closedBall (0:Ambient d) 1 ∪ g '' closedBall (0:Ambient d) 1)) := by
  rw [rawLowerPatch_eq_sheet,rawUpperPatch_eq_sheet d f g hfg,
    Set.image_union,Set.image_union]

end NormalizedSmoothReplacement
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.Geometry.MicroRecipe.gluedDiskSphereMap_image_lower,
      ``ExtendibilityPaper.Geometry.MicroRecipe.gluedDiskSphereMap_image_upper,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.rawLowerPatch_eq_sheet,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.rawUpperPatch_eq_sheet,
      ``ExtendibilityPaper.Geometry.NormalizedSmoothReplacement.rawPatches_union] do
    unless (← getEnv).contains decl do
      throwError "Missing audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
