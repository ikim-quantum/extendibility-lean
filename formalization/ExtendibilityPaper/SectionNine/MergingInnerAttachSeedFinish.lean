import ExtendibilityPaper.SectionNine.MergingInnerAttachSeed

/-!
# From the seed disk to the attaching disk, given continuation of levels

The seed disks `seedDisk ε` of `MergingInnerAttachSeed` are round for all small `ε > 0`.
This module records what follows from that and one further input, stated as a hypothesis
in exactly the form in which a continuation theorem delivers it:

  `hcont : ∀ ε, 0 < ε → ε ≤ τ → ∃ Ψ, Ψ '' seedDisk ε = seedDisk τ`

(an ambient diffeomorphism of the hyperplane carrying a lower superlevel of the excess
onto the one at level `τ`). Under `hcont`:

* `seedDisk τ` is the image of a round closed ball under a diffeomorphism of the
  hyperplane (`exists_diffeomorph_seedDisk_of_continuation`);
* for `τ = (1/16 + c) b²` this is the planar attaching set
  (`exists_diffeomorph_attachingPlanar_of_continuation`);
* the attaching disk itself is the image of a round closed ball under a `C∞` injective
  immersion of the whole hyperplane into the ambient space
  (`exists_smooth_disk_attachingDisk_of_continuation`).

Nothing here proves `hcont`; it is the only assumption beyond those of the seed.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

/-- The differential of a diffeomorphism of a normed space is injective. -/
theorem Seed.fderiv_diffeomorph_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Φ : E ≃ₘ[ℝ] E) (v : E) : Function.Injective (fderiv ℝ Φ v) := by
  have hΦ : DifferentiableAt ℝ Φ v := (Φ.contDiff.differentiable (by simp)) v
  have hΦs : DifferentiableAt ℝ Φ.symm (Φ v) := (Φ.symm.contDiff.differentiable (by simp)) _
  have hcomp : fderiv ℝ (Φ.symm ∘ Φ) v = (fderiv ℝ Φ.symm (Φ v)).comp (fderiv ℝ Φ v) :=
    fderiv_comp v hΦs hΦ
  have hid : (Φ.symm ∘ Φ) = id := by
    funext x
    simp
  rw [hid, fderiv_id] at hcomp
  intro x y hxy
  have h := congrArg (fderiv ℝ Φ.symm (Φ v)) hxy
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp] at h
  simpa using h

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
  (curv : F.toImmersedRegion.CurvatureBound ν s)

include curv in
/-- Given continuation of levels up to `τ`, the superlevel at `τ` is a round disk. -/
theorem exists_diffeomorph_seedDisk_of_continuation (hd : 2 ≤ d) (j : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i j) s) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    {τ : ℝ} (hτ : 0 < τ)
    (hcont : ∀ ε, 0 < ε → ε ≤ τ →
      ∃ Ψ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
        Ψ '' seedDisk F i ν hs tube j b ε = seedDisk F i ν hs tube j b τ) :
    ∃ r > 0, ∃ Φ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      Φ '' closedBall 0 r = seedDisk F i ν hs tube j b τ := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_diffeomorph_seedDisk F i ν hs tube curv hd j hΓ hb hbs
  have hε : 0 < min (ε₀/2) τ := lt_min (half_pos hε₀) hτ
  obtain ⟨r, hr, Φ, hΦ, _, _⟩ := h _ hε ((min_le_left _ _).trans_lt (half_lt_self hε₀))
  obtain ⟨Ψ, hΨ⟩ := hcont _ hε (min_le_right _ _)
  refine ⟨r, hr, Φ.trans Ψ, ?_⟩
  rw [Diffeomorph.coe_trans, image_comp, hΦ, hΨ]

include curv in
/-- Given continuation of levels up to `(1/16 + c) b²`, the planar attaching set is a round
disk. -/
theorem exists_diffeomorph_attachingPlanar_of_continuation (hd : 2 ≤ d) (j : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i j) s) {b c : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (hc : 0 < 1/16 + c)
    (hcont : ∀ ε, 0 < ε → ε ≤ (1/16 + c) * b^2 →
      ∃ Ψ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
        Ψ '' seedDisk F i ν hs tube j b ε = seedDisk F i ν hs tube j b ((1/16 + c) * b^2)) :
    ∃ r > 0, ∃ Φ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      Φ '' closedBall 0 r = attachingPlanar F i ν hs tube j b c := by
  rw [attachingPlanar_eq_seedDisk]
  exact exists_diffeomorph_seedDisk_of_continuation F i ν hs tube curv hd j hΓ hb hbs
    (mul_pos hc (pow_pos hb 2)) hcont

include curv in
/-- **The attaching disk as a smooth closed disk**, given continuation of levels: it is
the image of a round closed ball of the hyperplane under a `C∞` injective immersion of
the whole hyperplane into the ambient space. -/
theorem exists_smooth_disk_attachingDisk_of_continuation (hd : 2 ≤ d) (j : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i j) s) {b c : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (hc : 0 < c)
    (hcont : ∀ ε, 0 < ε → ε ≤ (1/16 + c) * b^2 →
      ∃ Ψ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
        Ψ '' seedDisk F i ν hs tube j b ε = seedDisk F i ν hs tube j b ((1/16 + c) * b^2)) :
    ∃ r > 0, ∃ e : normalHyperplane (capAxis i j) → Ambient d,
      ContDiff ℝ ∞ e ∧ Function.Injective e ∧ (∀ v, Function.Injective (fderiv ℝ e v)) ∧
        e '' closedBall 0 r = attachingDisk F i ν hs tube j b c := by
  obtain ⟨r, hr, Φ, hΦ⟩ := exists_diffeomorph_attachingPlanar_of_continuation F i ν hs tube curv
    hd j hΓ hb hbs (by linarith) hcont
  have hchart := contDiff_attachingChart F i ν hs tube j b
  refine ⟨r, hr, attachingChart F i ν hs tube j b ∘ Φ, hchart.comp Φ.contDiff,
    (attachingChart_injective F i ν hs tube j hb hbs).comp Φ.injective, fun v => ?_, ?_⟩
  · have hΦd : DifferentiableAt ℝ Φ v := (Φ.contDiff.differentiable (by simp)) v
    have hcd : DifferentiableAt ℝ (attachingChart F i ν hs tube j b) (Φ v) :=
      (hchart.differentiable (by simp)) _
    rw [fderiv_comp v hcd hΦd]
    exact (fderiv_attachingChart_injective F i ν hs tube curv j hb hbs (Φ v)).comp
      (Seed.fderiv_diffeomorph_injective Φ v)
  · rw [image_comp, hΦ, attachingDisk_eq_chart_image F i ν hs tube j hb hbs hc]

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_diffeomorph_seedDisk_of_continuation,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_diffeomorph_attachingPlanar_of_continuation,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_smooth_disk_attachingDisk_of_continuation] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_smooth_disk_attachingDisk_of_continuation
