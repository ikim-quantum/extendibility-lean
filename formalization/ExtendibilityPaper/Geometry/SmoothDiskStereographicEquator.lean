import ExtendibilityPaper.Geometry.SmoothDiskEquatorNormalRays

/-!
# The stereographic rim is the actual embedded equator

The rational parametrization restricts to the identity on the unit sphere of
the horizontal hyperplane. Its physical rim is therefore exactly the image
of the corresponding equator of the original boundary sphere. Both signs
of a coordinate axis give the same actual equator, so its reach hypothesis
transfers directly. Compactness and injectivity also give an actual rim
homeomorphism, including the empty dimension-one case.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry
namespace RoundBall

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On the unit rim the rational inverse is literally the horizontal inclusion. -/
theorem inverseStereo_of_norm_eq_one (n : E) {v : normalHyperplane n} (hv : ‖v‖ = 1) :
    inverseStereo n v = (v : E) := by
  norm_num [inverseStereo,hv,smul_smul]

end RoundBall

namespace SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (n : Ambient d) (hn : ‖n‖ = 1)

/-- The literal stereographic rim is the actual equator of the source sphere,
pushed forward by the raw embedded disk. -/
theorem stereographicRim_eq_boundary_equator :
    F.stereographicRim n hn = F.boundaryMap '' {x : Boundary d | ⟪n,x.val⟫_ℝ = 0} := by
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    refine ⟨inverseStereoSphere n hn v,?_,rfl⟩
    change ⟪n,inverseStereo n v⟫_ℝ = 0
    rw [inverseStereo_inner n hn,mem_sphere_zero_iff_norm.mp hv]
    norm_num
  · rintro ⟨x,hx,rfl⟩
    let v : normalHyperplane n :=
      ⟨x.val,Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hx⟩
    have hv : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp x.property
    refine ⟨v,mem_sphere_zero_iff_norm.mpr hv,?_⟩
    apply congrArg F.boundaryMap
    apply Subtype.ext
    exact inverseStereo_of_norm_eq_one n hv

/-- Reversing the chosen axis leaves the physical equator unchanged. -/
theorem stereographicRim_neg :
    F.stereographicRim (-n) (by simpa using hn) = F.stereographicRim n hn := by
  rw [F.stereographicRim_eq_boundary_equator,F.stereographicRim_eq_boundary_equator]
  congr 1
  ext x
  simp

/-- Positive coordinate-axis stereography gives the exact recipe equator. -/
theorem stereographicRim_single (i : Fin d) :
    F.stereographicRim (EuclideanSpace.single i (1 : ℝ)) (by simp) = F.equator i := by
  rw [F.stereographicRim_eq_boundary_equator]
  congr 1
  ext x
  simp [RoundBall.coordinateEquator,EuclideanSpace.inner_single_left]

/-- The opposite coordinate-axis chart gives that same exact recipe equator. -/
theorem stereographicRim_neg_single (i : Fin d) :
    F.stereographicRim (-EuclideanSpace.single i (1 : ℝ)) (by simp) = F.equator i := by
  rw [F.stereographicRim_neg (EuclideanSpace.single i (1 : ℝ)) (by simp),
    F.stereographicRim_single]

theorem hasReach_stereographicRim_single (i : Fin d) {R : ℝ} (hΓ : HasReach (F.equator i) R) :
    HasReach (F.stereographicRim (EuclideanSpace.single i (1 : ℝ)) (by simp)) R := by
  rwa [F.stereographicRim_single]

theorem hasReach_stereographicRim_neg_single (i : Fin d) {R : ℝ} (hΓ : HasReach (F.equator i) R) :
    HasReach (F.stereographicRim (-EuclideanSpace.single i (1 : ℝ)) (by simp)) R := by
  rwa [F.stereographicRim_neg_single]

/-- Compact continuous injection supplies an actual homeomorphism from the
horizontal unit sphere onto its literal physical rim. -/
def stereographicRimHomeomorph : sphere (0 : normalHyperplane n) 1 ≃ₜ F.stereographicRim n hn := by
  let g : sphere (0 : normalHyperplane n) 1 → F.stereographicRim n hn :=
    fun v => ⟨F.stereographicBoundaryParam n hn v.val,⟨v.val,v.property,rfl⟩⟩
  have hg : Continuous g := ((F.contDiff_stereographicBoundaryParam n hn).continuous.comp
    continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective g := by
    intro v w he
    apply Subtype.ext
    exact F.stereographicBoundaryParam_injective n hn (congrArg Subtype.val he)
  have hsurj : Function.Surjective g := by
    rintro ⟨z,v,hv,rfl⟩
    exact ⟨⟨v,hv⟩,rfl⟩
  have : CompactSpace (sphere (0 : normalHyperplane n) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact (Equiv.ofBijective g ⟨hinj,hsurj⟩).toHomeomorphOfContinuousClosed hg hg.isClosedMap

@[simp] theorem stereographicRimHomeomorph_apply (v : sphere (0 : normalHyperplane n) 1) :
    (F.stereographicRimHomeomorph n hn v).val = F.stereographicBoundaryParam n hn v.val := rfl

/-- The same actual map, with its codomain identified as the source equator image. -/
def stereographicEquatorHomeomorph : sphere (0 : normalHyperplane n) 1 ≃ₜ
    (F.boundaryMap '' {x : Boundary d | ⟪n,x.val⟫_ℝ = 0}) :=
  (F.stereographicRimHomeomorph n hn).trans
    (Homeomorph.setCongr (F.stereographicRim_eq_boundary_equator n hn))

/-- Coordinate form ready for the manuscript's literal equator. -/
def coordinateEquatorRimHomeomorph (i : Fin d) :
    sphere (0 : normalHyperplane (EuclideanSpace.single i (1 : ℝ))) 1 ≃ₜ F.equator i :=
  (F.stereographicRimHomeomorph (EuclideanSpace.single i (1 : ℝ)) (by simp)).trans
    (Homeomorph.setCongr (F.stereographicRim_single i))

@[simp] theorem coordinateEquatorRimHomeomorph_apply (i : Fin d)
    (v : sphere (0 : normalHyperplane (EuclideanSpace.single i (1 : ℝ))) 1) :
    (F.coordinateEquatorRimHomeomorph i v).val =
      F.stereographicBoundaryParam (EuclideanSpace.single i (1 : ℝ)) (by simp) v.val := rfl

end SmoothDiskEmbedding
end ExtendibilityPaper.Geometry

open Lean Elab Command in
run_cmd do
  for decl in #[
    ``ExtendibilityPaper.Geometry.RoundBall.inverseStereo_of_norm_eq_one,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicRim_eq_boundary_equator,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicRim_neg,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicRim_single,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicRim_neg_single,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.hasReach_stereographicRim_single,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.hasReach_stereographicRim_neg_single,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicRimHomeomorph,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicRimHomeomorph_apply,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicEquatorHomeomorph,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.coordinateEquatorRimHomeomorph,
    ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.coordinateEquatorRimHomeomorph_apply] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
