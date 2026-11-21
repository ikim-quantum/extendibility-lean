import ExtendibilityPaper.Geometry.OutwardNormalFamilyCollar
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set
open scoped Manifold ContDiff
namespace ExtendibilityPaper.Geometry.OutwardNormalFamily
variable {d : ℕ} [NeZero d]
variable {N : Type*} [TopologicalSpace N] [ChartedSpace (Ambient (d-1)) N]
variable [IsManifold (𝓡 (d-1)) ∞ N]

/-- Preferred boundary coordinate changes leave the genuine inward coordinate unchanged. -/
theorem tangentCoordChange_collar_snd (x y z : N)
    (hx : z ∈ (extChartAt (𝓡 (d-1)) x).source)
    (hy : z ∈ (extChartAt (𝓡 (d-1)) y).source)
    (v : Ambient (d-1) × Ambient 1) :
    (tangentCoordChange ((𝓡 (d-1)).prod (𝓡∂ 1))
      (x,(0 : EuclideanHalfSpace 1)) (y,(0 : EuclideanHalfSpace 1)) (z,(0 : EuclideanHalfSpace 1)) v).2 = v.2 := by
  let I := (𝓡 (d-1)).prod (𝓡∂ 1)
  let G := extChartAt I (y,(0 : EuclideanHalfSpace 1)) ∘
    (extChartAt I (x,(0 : EuclideanHalfSpace 1))).symm
  let q := extChartAt I (x,(0 : EuclideanHalfSpace 1)) (z,(0 : EuclideanHalfSpace 1))
  have hxs : (z,(0 : EuclideanHalfSpace 1)) ∈ (extChartAt I (x,(0 : EuclideanHalfSpace 1))).source := by
    rw [extChartAt_prod]
    exact ⟨hx, mem_extChartAt_source _⟩
  have hys : (z,(0 : EuclideanHalfSpace 1)) ∈ (extChartAt I (y,(0 : EuclideanHalfSpace 1))).source := by
    rw [extChartAt_prod]
    exact ⟨hy, mem_extChartAt_source _⟩
  have hq : q ∈ range I := (extChartAt_target_subset_range _)
    ((extChartAt I (x,(0 : EuclideanHalfSpace 1))).map_source hxs)
  have hsource : q ∈ ((extChartAt I (x,(0 : EuclideanHalfSpace 1))).symm ≫ extChartAt I (y,(0 : EuclideanHalfSpace 1))).source := by
    refine ⟨(extChartAt I (x,(0 : EuclideanHalfSpace 1))).map_source hxs, ?_⟩
    change (extChartAt I (x,(0 : EuclideanHalfSpace 1))).symm q ∈ (extChartAt I (y,(0 : EuclideanHalfSpace 1))).source
    change (extChartAt I (x,(0 : EuclideanHalfSpace 1))).symm
      ((extChartAt I (x,(0 : EuclideanHalfSpace 1))) (z,0)) ∈ (extChartAt I (y,(0 : EuclideanHalfSpace 1))).source
    rw [(extChartAt I (x,(0 : EuclideanHalfSpace 1))).left_inv hxs]
    exact hys
  have hg := (contDiffWithinAt_ext_coord_change (I := I) (n := (∞ : WithTop ℕ∞))
    (y,(0 : EuclideanHalfSpace 1)) (x,(0 : EuclideanHalfSpace 1)) hsource).differentiableWithinAt (by simp)
  let sndL : (Ambient (d-1) × Ambient 1) →L[ℝ] Ambient 1 := ContinuousLinearMap.snd ℝ _ _
  have hs := sndL.hasFDerivAt.comp_hasFDerivWithinAt q hg.hasFDerivWithinAt
  have he : ∀ t ∈ range I, (sndL ∘ G) t = sndL t := by
    rintro t ⟨p,rfl⟩
    change (G (I p)).2 = (I p).2
    simp only [G, I, Function.comp_apply, extChartAt_prod]
    change (𝓡∂ 1) ((𝓡∂ 1).symm ((𝓡∂ 1) p.2)) = (𝓡∂ 1) p.2
    exact congrArg (𝓡∂ 1) ((𝓡∂ 1).left_inv p.2)
  have hu := I.uniqueDiffOn q hq
  have hd := (hs.congr (fun t ht => (he t ht).symm) (he q hq).symm).fderivWithin hu
  have hid := sndL.hasFDerivAt.hasFDerivWithinAt.fderivWithin hu
  rw [hid] at hd
  have hh := congrArg (fun L => L v) hd
  exact hh.symm

/-- The actual tangent coordinate change between two boundary charts. -/
def collarCoordinateEquiv (x y : N) (hy : y ∈ (extChartAt (𝓡 (d-1)) x).source) :
    (Ambient (d-1) × Ambient 1) ≃L[ℝ] (Ambient (d-1) × Ambient 1) := by
  let I := (𝓡 (d-1)).prod (𝓡∂ 1)
  let a := (x,(0 : EuclideanHalfSpace 1))
  let b := (y,(0 : EuclideanHalfSpace 1))
  have ha : b ∈ (extChartAt I a).source := by rw [extChartAt_prod]; exact ⟨hy,mem_extChartAt_source _⟩
  have hb : b ∈ (extChartAt I b).source := mem_extChartAt_source _
  exact { tangentCoordChange I a b b with
    invFun := tangentCoordChange I b a b
    left_inv := fun v => (tangentCoordChange_comp (I := I) (w := a) (x := b) (y := a) (z := b) (v := v) ⟨⟨ha,hb⟩,ha⟩).trans
      (tangentCoordChange_self ha)
    right_inv := fun v => (tangentCoordChange_comp (I := I) (w := b) (x := a) (y := b) (z := b) (v := v) ⟨⟨hb,ha⟩,hb⟩).trans
      (tangentCoordChange_self hb)
    continuous_toFun := (tangentCoordChange I a b b).continuous
    continuous_invFun := (tangentCoordChange I b a b).continuous }

theorem dualConormal_collarCoordinateEquiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (x y : N)
    (hy : y ∈ (extChartAt (𝓡 (d-1)) x).source)
    (A : (Ambient (d-1) × Ambient 1) ≃L[ℝ] E) :
    dualConormal ((collarCoordinateEquiv x y hy).trans A)
      (ImmersedRegion.InnerNormalCollar.depthCovector d) =
    dualConormal A (ImmersedRegion.InnerNormalCollar.depthCovector d) := by
  apply ext_inner_right ℝ
  intro v
  simp only [dualConormal, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
  change (tangentCoordChange ((𝓡 (d-1)).prod (𝓡∂ 1))
    (y,(0 : EuclideanHalfSpace 1)) (x,0) (y,0) (A.symm v)).2 0 = (A.symm v).2 0
  rw [tangentCoordChange_collar_snd y x y (mem_extChartAt_source _) hy]

end ExtendibilityPaper.Geometry.OutwardNormalFamily

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``ExtendibilityPaper.Geometry.OutwardNormalFamily.tangentCoordChange_collar_snd,
      ``ExtendibilityPaper.Geometry.OutwardNormalFamily.collarCoordinateEquiv,
      ``ExtendibilityPaper.Geometry.OutwardNormalFamily.dualConormal_collarCoordinateEquiv] do
    for ax in ← Lean.collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
