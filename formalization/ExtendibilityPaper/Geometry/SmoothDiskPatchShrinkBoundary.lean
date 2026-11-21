import ExtendibilityPaper.Geometry.SmoothDiskPatchShrink

/-! # The patch shrink preserves the entire original boundary

The strict normal tube meets the original boundary precisely at depth zero.
The actual fiber motion preserves that depth and is surjective on the central
fiber. Together with its fixed exterior, this proves equality of the entire
boundary image, without any conclusion about complementary components.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding
open RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖=1)
variable {R k : ℝ} (hR : 0<R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))

include hR hTube in
/-- No nonzero strict normal depth is another point of the original boundary. -/
theorem stereographicNormalMap_mem_boundary_iff
    (p : normalHyperplane n × ℝ) (hp : |p.2|<R) :
    F.stereographicNormalMap normal n hn p ∈ range F.boundaryMap ↔ p.2=0 := by
  constructor
  · rintro ⟨x,hx⟩
    have he : (inverseStereoSphere n hn p.1,p.2)=(x,0) :=
      hTube ⟨mem_univ _,abs_lt.mp hp⟩
        ⟨mem_univ _,by constructor <;> linarith⟩ (by
          simpa only [stereographicNormalMap,stereographicBoundaryParam,
            stereographicNormal,WorkingCollar.normalTube,zero_smul,add_zero,
            boundaryMap] using hx.symm)
    exact congrArg Prod.snd he
  · intro ht
    refine ⟨inverseStereoSphere n hn p.1,?_⟩
    simp only [stereographicNormalMap,ht,zero_smul,add_zero,stereographicBoundaryParam]

include hR hTube in
/-- Boundary points inside the physical support have genuine central-fiber
coordinates, with no coverage assumption on the opposite sphere pole. -/
theorem exists_stereographic_of_boundary_mem_patchShrinkSupport
    {z : Ambient d} (hz : z∈range F.boundaryMap)
    (hs : z∈F.patchShrinkSupport normal n hn R) :
    ∃ v : normalHyperplane n, z=F.stereographicBoundaryParam n hn v := by
  rcases hs with ⟨⟨v,t⟩,hp,rfl⟩
  have ht : |t|<R := abs_lt.mpr
    (show -R<t ∧ t<R from by constructor <;> linarith [hp.2.1,hp.2.2])
  have ht0 := (F.stereographicNormalMap_mem_boundary_iff normal n hn hR hTube (v,t) ht).mp hz
  change t=0 at ht0
  exact ⟨v,by simp only [stereographicNormalMap,ht0,zero_smul,add_zero]⟩

variable (hc : F.toImmersedRegion.CurvatureBound normal R)
variable (hk : 0<k) (hk1 : k≤1)

/-- The boundary formula extends to every stereographic coordinate, using
the actual radial diffeomorphism outside the marked unit disk. -/
theorem patchShrink_apply_stereographicBoundary (v : normalHyperplane n) :
    F.patchShrink normal n hn hR hc hTube hk hk1 (F.stereographicBoundaryParam n hn v) =
      F.stereographicBoundaryParam n hn (CompactRadialShrink.radialMap k v) := by
  have h := F.patchShrink_apply_normalCoordinates normal n hn hR hc hTube hk hk1 (v,0)
    (by simpa using hR)
  simpa only [CompactFiberShrink.fiberMap,CompactFiberShrink.factor_zero,
    stereographicNormalMap,zero_smul,add_zero] using h

/-- The full original physical boundary, including the unmarked part, is
preserved exactly by the same ambient diffeomorphism. -/
theorem patchShrink_image_boundary :
    F.patchShrink normal n hn hR hc hTube hk hk1 '' range F.boundaryMap =
      range F.boundaryMap := by
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    by_cases hs : z∈F.patchShrinkSupport normal n hn R
    · obtain ⟨v,rfl⟩ := F.exists_stereographic_of_boundary_mem_patchShrinkSupport
        normal n hn hR hTube hz hs
      rw [F.patchShrink_apply_stereographicBoundary normal n hn hR hTube hc hk hk1]
      exact ⟨inverseStereoSphere n hn (CompactRadialShrink.radialMap k v),rfl⟩
    · rw [F.patchShrink_fixed normal n hn hR hc hTube hk hk1 hs]
      exact hz
  · intro z hz
    by_cases hs : z∈F.patchShrinkSupport normal n hn R
    · obtain ⟨v,rfl⟩ := F.exists_stereographic_of_boundary_mem_patchShrinkSupport
        normal n hn hR hTube hz hs
      obtain ⟨w,hw⟩ := (CompactRadialShrink.radialMap_bijective
        (E:=normalHyperplane n) hk hk1).surjective v
      refine ⟨F.stereographicBoundaryParam n hn w,⟨inverseStereoSphere n hn w,rfl⟩,?_⟩
      rw [F.patchShrink_apply_stereographicBoundary normal n hn hR hTube hc hk hk1,hw]
    · exact ⟨z,hz,F.patchShrink_fixed normal n hn hR hc hTube hk hk1 hs⟩

theorem patchShrink_mem_boundary_iff (z : Ambient d) :
    F.patchShrink normal n hn hR hc hTube hk hk1 z ∈ range F.boundaryMap ↔
      z ∈ range F.boundaryMap := by
  constructor
  · intro hz
    rw [← F.patchShrink_image_boundary normal n hn hR hTube hc hk hk1] at hz
    rcases hz with ⟨w,hw,he⟩
    exact (F.patchShrink normal n hn hR hc hTube hk hk1).injective he ▸ hw
  · intro hz
    rw [← F.patchShrink_image_boundary normal n hn hR hTube hc hk hk1]
    exact ⟨z,hz,rfl⟩

theorem patchShrink_symm_mem_boundary_iff (z : Ambient d) :
    (F.patchShrink normal n hn hR hc hTube hk hk1).symm z ∈ range F.boundaryMap ↔
      z ∈ range F.boundaryMap := by
  simpa only [Diffeomorph.apply_symm_apply] using
    (F.patchShrink_mem_boundary_iff normal n hn hR hTube hc hk hk1
      ((F.patchShrink normal n hn hR hc hTube hk hk1).symm z)).symm

theorem patchShrink_symm_image_boundary :
    (F.patchShrink normal n hn hR hc hTube hk hk1).symm '' range F.boundaryMap =
      range F.boundaryMap := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact (F.patchShrink_symm_mem_boundary_iff normal n hn hR hTube hc hk hk1 w).mpr hw
  · intro hz
    exact ⟨F.patchShrink normal n hn hR hc hTube hk hk1 z,
      (F.patchShrink_mem_boundary_iff normal n hn hR hTube hc hk hk1 z).mpr hz,
      (F.patchShrink normal n hn hR hc hTube hk hk1).symm_apply_apply z⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.stereographicNormalMap_mem_boundary_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_stereographic_of_boundary_mem_patchShrinkSupport,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_apply_stereographicBoundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_image_boundary,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_mem_boundary_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_symm_mem_boundary_iff,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.patchShrink_symm_image_boundary] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
