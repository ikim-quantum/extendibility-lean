import ExtendibilityPaper.SectionNine.ReverseArmMetricAscent
import ExtendibilityPaper.SectionNine.ReverseArmMetricSmooth
import ExtendibilityPaper.SectionNine.BridgeCapRimExtension

/-! # The squared distance to the equator of any smooth disk

The marked equator of a smooth disk is the common zero set, in the image of
a chart of the disk, of the squared norm of the chart coordinate minus one
and of the marked coordinate. The two differentials are jointly surjective
on the equator, since the chart is a diffeomorphism and a unit vector with
vanishing marked coordinate is orthogonal to the marked axis. With reach `R`
of the equator, the squared distance to the equator is therefore `C∞` on
the open tube of radius `R`. Only the disk and the reach of its equator
enter. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 80000
open Set Function Metric Topology Filter
open scoped ContDiff InnerProductSpace
namespace ExtendibilityPaper.SectionNine.ReverseArmMetricLevel
open ExtendibilityPaper.Geometry RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

/-- The squared distance to the equator of a smooth disk is smooth on the
tube of the reach of the equator. -/
theorem contDiffOn_equator_infDist_sq {R : ℝ} (hR : 0 < R) (hΓ : HasReach (F.equator i) R) :
    ContDiffOn ℝ ∞ (fun z : Ambient d => infDist z (F.equator i) ^ 2)
      (thickening R (F.equator i)) := by
  obtain ⟨e,hsrc,hsm,hinv,heq⟩ := BridgeSpine.chart_of_disk_embedding F
  have hnorm (n : Boundary d) : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hball (n : Boundary d) : n.val ∈ closedBall (0 : Ambient d) 1 :=
    mem_closedBall_zero_iff.mpr (le_of_eq (hnorm n))
  have hmemS (n : Boundary d) : n.val ∈ e.source := hsrc (hball n)
  have hb (n : Boundary d) : F.boundaryMap n = e n.val := by
    rw [heq (hball n), F.ambientMap_of_mem (hball n)]
    rfl
  apply StandardMerging.RegularPair.contDiffOn_infDist_sq (F.isCompact_equator i) hR hΓ
    e.open_target (g₁ := fun y => ‖e.symm y‖^2 - 1) (g₂ := fun y => (e.symm y) i)
  · exact ((contDiff_norm_sq ℝ).comp_contDiffOn hinv).sub contDiffOn_const
  · exact (EuclideanSpace.proj i : Ambient d →L[ℝ] ℝ).contDiff.comp_contDiffOn hinv
  · rintro _ ⟨n,_,rfl⟩
    rw [hb]
    exact e.map_source (hmemS n)
  · rintro _ ⟨n,hn,rfl⟩
    rw [hb]
    constructor
    · change ‖e.symm (e n.val)‖^2 - 1 = 0
      rw [e.left_inv (hmemS n), hnorm]
      norm_num
    · change (e.symm (e n.val)) i = 0
      rw [e.left_inv (hmemS n)]
      exact hn
  · intro y hy h1 h2
    have h1' : ‖e.symm y‖^2 - 1 = 0 := h1
    have hx1 : ‖e.symm y‖ = 1 :=
      (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
    refine ⟨⟨e.symm y,mem_sphere_zero_iff_norm.mpr hx1⟩,h2,?_⟩
    rw [hb]
    exact e.right_inv hy
  · rintro _ ⟨n,hn,rfl⟩
    rw [hb]
    have hn' : n.val i = 0 := hn
    have hxs := hmemS n
    have hyt : e n.val ∈ e.target := e.map_source hxs
    have hde : HasFDerivAt e (fderiv ℝ e n.val) n.val :=
      ((hsm.contDiffAt (e.open_source.mem_nhds hxs)).differentiableAt (by simp)).hasFDerivAt
    have hds : HasFDerivAt e.symm (fderiv ℝ e.symm (e n.val)) (e n.val) :=
      ((hinv.contDiffAt (e.open_target.mem_nhds hyt)).differentiableAt (by simp)).hasFDerivAt
    have hid : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ (Ambient d)) n.val :=
      (hasFDerivAt_id n.val).congr_of_eventuallyEq (e.eventually_left_inverse hxs)
    have hcomp : (fderiv ℝ e.symm (e n.val)).comp (fderiv ℝ e n.val) =
        ContinuousLinearMap.id ℝ (Ambient d) := (hds.comp n.val hde).unique hid
    have hback (v : Ambient d) : fderiv ℝ e.symm (e n.val) (fderiv ℝ e n.val v) = v :=
      congrArg (fun T : Ambient d →L[ℝ] Ambient d => T v) hcomp
    have hsymm : e.symm (e n.val) = n.val := e.left_inv hxs
    have h1 : HasFDerivAt (fun y => ‖e.symm y‖^2 - 1)
        ((2 • innerSL ℝ (e.symm (e n.val))).comp (fderiv ℝ e.symm (e n.val))) (e n.val) :=
      ((hasStrictFDerivAt_norm_sq (e.symm (e n.val))).hasFDerivAt.comp (e n.val) hds).sub_const 1
    have h2 : HasFDerivAt (fun y => (e.symm y) i)
        ((EuclideanSpace.proj i : Ambient d →L[ℝ] ℝ).comp (fderiv ℝ e.symm (e n.val)))
        (e n.val) :=
      (EuclideanSpace.proj i : Ambient d →L[ℝ] ℝ).hasFDerivAt.comp (e n.val) hds
    rintro ⟨s,t⟩
    refine ⟨fderiv ℝ e n.val ((s/2) • n.val + t • EuclideanSpace.single i (1:ℝ)),?_⟩
    apply Prod.ext
    · change fderiv ℝ (fun y => ‖e.symm y‖^2 - 1) (e n.val) _ = s
      rw [h1.fderiv, ContinuousLinearMap.comp_apply, hback, hsymm]
      have hv : (innerSL ℝ n.val) ((s/2) • n.val + t • EuclideanSpace.single i (1:ℝ)) = s/2 := by
        change ⟪n.val,(s/2) • n.val + t • EuclideanSpace.single i (1:ℝ)⟫_ℝ = s/2
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, hnorm, EuclideanSpace.inner_single_right, hn']
        simp
      simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply]
      rw [hv, two_nsmul]
      ring
    · change fderiv ℝ (fun y => (e.symm y) i) (e n.val) _ = t
      rw [h2.fderiv, ContinuousLinearMap.comp_apply, hback]
      change ((s/2) • n.val + t • EuclideanSpace.single i (1:ℝ)) i = t
      simp [hn']

end ExtendibilityPaper.SectionNine.ReverseArmMetricLevel

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.contDiffOn_equator_infDist_sq] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmMetricLevel.contDiffOn_equator_infDist_sq
