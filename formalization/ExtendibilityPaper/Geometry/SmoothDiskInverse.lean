import ExtendibilityPaper.Geometry.SmoothDiskRegularClosed

/-!
# Smoothness of the actual inverse of a raw embedded disk

The inverse is already continuous by compactness. Its within derivative is
the inverse of the actual forward derivative. Bootstrapping this identity
proves smoothness up to the boundary, without an ambient extension theorem.
-/

noncomputable section
open Set Filter Topology Function Metric
open scoped ContDiff Manifold
set_option backward.isDefEq.respectTransparency false

namespace ExtendibilityPaper.Geometry.EmbeddedBoundary

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S : Set E} {f : E → V}

/-- Smoothness of the inverse on the literal compact image. The target set
need not be convex or supplied with unique differentiability. -/
theorem contDiffOn_invFunOn (hS : IsCompact S) (hs : UniqueDiffOn ℝ S)
    (hf : ContDiffOn ℝ ∞ f S) (hinj : InjOn f S)
    (hDf : ∀ x ∈ S, ∃ A : E ≃L[ℝ] V,
      HasFDerivWithinAt f (A : E →L[ℝ] V) S x) :
    ContDiffOn ℝ ∞ (invFunOn f S) (f '' S) := by
  let g : V → E := invFunOn f S
  let D : V → V →L[ℝ] E := fun y => (fderivWithin ℝ f S (g y)).inverse
  have hg : ContinuousOn g (f '' S) := continuousOn_invFunOn hS hf.continuousOn hinj
  have hmaps : MapsTo g (f '' S) S := fun y hy => invFunOn_mem hy
  have hder : ∀ y ∈ f '' S, HasFDerivWithinAt g (D y) (f '' S) y := by
    intro y hy
    obtain ⟨A,hA⟩ := hDf (g y) (hmaps hy)
    have hAg : fderivWithin ℝ f S (g y) = (A : E →L[ℝ] V) :=
      hA.fderivWithin (hs _ (hmaps hy))
    have hgD := hA.of_local_left_inverse ((hg y hy).tendsto_nhdsWithin hmaps) hy (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact invFunOn_eq hz)
    simpa [D,hAg] using hgD
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hg
  | succ n ih =>
    have hD : ContDiffOn ℝ (n : ℕ∞ω) D (f '' S) := by
      have hc : ContDiffOn ℝ (n : ℕ∞ω) (fun y => fderivWithin ℝ f S (g y)) (f '' S) :=
        (hf.fderivWithin hs (by simp)).comp ih hmaps
      intro y hy
      obtain ⟨A,hA⟩ := hDf (g y) (hmaps hy)
      have hAg : fderivWithin ℝ f S (g y) = (A : E →L[ℝ] V) :=
        hA.fderivWithin (hs _ (hmaps hy))
      have hi : ContDiffAt ℝ (n : ℕ∞ω) ContinuousLinearMap.inverse
          (fderivWithin ℝ f S (g y)) := by
        rw [hAg]
        exact contDiffAt_map_inverse A
      exact hi.comp_contDiffWithinAt y (hc y hy)
    rw [Nat.cast_add, Nat.cast_one]
    apply (contDiffOn_succ_iff_hasFDerivWithinAt (by simp : (n : ℕ∞ω) ≠ ∞)).mpr
    intro y hy
    refine ⟨f '' S, ?_, ?_, D, hder, hD⟩
    · rw [insert_eq_of_mem hy]
      exact self_mem_nhdsWithin
    · simp

end ExtendibilityPaper.Geometry.EmbeddedBoundary

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- A total ambient representative of the actual disk inverse; only its
values on the physical image are used. -/
def ambientInverse : Ambient d → Ambient d :=
  invFunOn F.ambientMap (closedBall 0 1)

@[simp] theorem ambientInverse_map (x : RoundBall.Source d) :
    F.ambientInverse (F.map x) = x.val := by
  rw [← F.ambientMap_coe x]
  exact F.ambientMap_injOn.leftInvOn_invFunOn x.property

theorem ambientInverse_mem {z : Ambient d} (hz : z ∈ F.image) :
    F.ambientInverse z ∈ closedBall 0 1 := by
  apply invFunOn_mem
  change z ∈ F.ambientMap '' closedBall 0 1
  rwa [F.ambientMap_image_closedBall]

theorem ambientMap_ambientInverse {z : Ambient d} (hz : z ∈ F.image) :
    F.ambientMap (F.ambientInverse z) = z := by
  apply invFunOn_eq
  change z ∈ F.ambientMap '' closedBall 0 1
  rwa [F.ambientMap_image_closedBall]

theorem ambientInverse_eq_imageHomeomorph (z : F.image) :
    F.ambientInverse z.val = (F.imageHomeomorph.symm z).val := by
  have he : F.map (F.imageHomeomorph.symm z) = z.val :=
    congrArg Subtype.val (F.imageHomeomorph.apply_symm_apply z)
  rw [← he,F.ambientInverse_map]

/-- The genuine inverse is smooth within the entire closed physical disk,
including its frontier. -/
theorem contDiffOn_ambientInverse : ContDiffOn ℝ ∞ F.ambientInverse F.image := by
  rw [← F.ambientMap_image_closedBall]
  exact EmbeddedBoundary.contDiffOn_invFunOn (isCompact_closedBall _ _)
    (uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact ⟨0,mem_ball_self (by norm_num)⟩))
    F.contDiffOn_ambientMap F.ambientMap_injOn
    (fun _ hx => F.exists_ambientMap_derivative_equiv hx)

/-- Smoothness into the raw disk can be tested using the actual physical
embedding. The inverse-regularity assertion is proved, not assumed. -/
theorem contMDiffOn_of_map_comp
    {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [TopologicalSpace X] [ChartedSpace H X]
    {u : X → RoundBall.Source d} {s : Set X}
    (hu : ContMDiffOn I (𝓡 d) ∞ (fun x => F.map (u x)) s) :
    ContMDiffOn I (𝓡∂ d) ∞ u s := by
  apply (RoundBall.contMDiffOn_iff_coe d).mpr
  have hc := F.contDiffOn_ambientInverse.contMDiffOn.comp hu
    (show MapsTo (fun x => F.map (u x)) s F.image from fun x _ => ⟨u x,rfl⟩)
  apply hc.congr
  intro x hx
  exact (F.ambientInverse_map (u x)).symm

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.EmbeddedBoundary.contDiffOn_invFunOn,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contDiffOn_ambientInverse,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.contMDiffOn_of_map_comp] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
