import ExtendibilityPaper.SectionNine.MergingInnerAttachSeedFinish
import ExtendibilityPaper.SectionNine.MergingAttachContinuation

/-!
# The attaching disk is a smooth closed disk

The seed disks of `MergingInnerAttachSeed` are round for all small levels, and
`capSuperlevel_continuation` of `MergingAttachContinuation` carries any positive level
onto any higher level up to `3b²/32` by a diffeomorphism of the hyperplane. The cap-side
superlevels there are literally the seed disks here, so the continuation hypothesis of
`MergingInnerAttachSeedFinish` is discharged:

* `exists_diffeomorph_attachingPlanar`: for `-1/16 < c ≤ 1/32` the planar attaching set is
  the image of a round closed ball under a diffeomorphism of the hyperplane;
* `exists_smooth_disk_attachingDisk`: for `0 < c ≤ 1/32` the attaching disk is the image of
  a round closed ball under a `C∞` injective immersion of the hyperplane into the ambient
  space.

This module depends on `MergingAttachContinuation`, which is owned by another worker.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory Filter Topology
open scoped ContDiff Manifold InnerProductSpace NNReal

namespace ExtendibilityPaper.SectionNine.StandardMerging.InnerCap
open Geometry Geometry.RoundBall

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
variable (ν : F.toImmersedRegion.UnitNormal) {s : ℝ} (hs : 0 < s)
  (tube : InjOn (WorkingCollar.normalTube F.toImmersedRegion ν) (univ ×ˢ Ioo (-s) s))
  (curv : F.toImmersedRegion.CurvatureBound ν s)

/-- The cap-side superlevels of the continuation are the seed disks. -/
theorem capSuperlevel_eq_seedDisk (j : Bool) (b t : ℝ) :
    capSuperlevel F i ν hs tube j b t = seedDisk F i ν hs tube j b t := by
  ext v
  simp only [capSuperlevel, seedDisk, Set.mem_ofPred_eq, mem_closedBall_zero_iff]

include curv in
/-- The continuation hypothesis of `MergingInnerAttachSeedFinish`, for levels up to
`3b²/32`. -/
theorem exists_seedDisk_continuation (hd : 2 ≤ d) (j : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i j) s) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    {τ : ℝ} (hτ : τ ≤ 3*b^2/32) (ε : ℝ) (hε : 0 < ε) (hετ : ε ≤ τ) :
    ∃ Ψ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      Ψ '' seedDisk F i ν hs tube j b ε = seedDisk F i ν hs tube j b τ := by
  have H : AttachData F i ν j s b := ⟨hd, curv, hΓ, hb, hbs⟩
  obtain ⟨Ψ, hΨ, _⟩ := capSuperlevel_continuation F i ν hs tube j H hε hετ hτ one_pos
  rw [capSuperlevel_eq_seedDisk, capSuperlevel_eq_seedDisk] at hΨ
  exact ⟨Ψ, hΨ⟩

include curv in
/-- **Every cap-side superlevel of the excess up to `3b²/32` is a round disk.** -/
theorem exists_diffeomorph_seedDisk_of_le (hd : 2 ≤ d) (j : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i j) s) {b : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 3*b^2/32) :
    ∃ r > 0, ∃ Φ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      Φ '' closedBall 0 r = seedDisk F i ν hs tube j b τ :=
  exists_diffeomorph_seedDisk_of_continuation F i ν hs tube curv hd j hΓ hb hbs hτ0
    (exists_seedDisk_continuation F i ν hs tube curv hd j hΓ hb hbs hτ)

include curv in
/-- **The planar attaching set is a round disk**, for `-1/16 < c ≤ 1/32`. -/
theorem exists_diffeomorph_attachingPlanar (hd : 2 ≤ d) (j : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i j) s) {b c : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (hc : 0 < 1/16 + c) (hc1 : c ≤ 1/32) :
    ∃ r > 0, ∃ Φ : normalHyperplane (capAxis i j) ≃ₘ[ℝ] normalHyperplane (capAxis i j),
      Φ '' closedBall 0 r = attachingPlanar F i ν hs tube j b c :=
  exists_diffeomorph_attachingPlanar_of_continuation F i ν hs tube curv hd j hΓ hb hbs hc
    (exists_seedDisk_continuation F i ν hs tube curv hd j hΓ hb hbs
      (by nlinarith [sq_nonneg b]))

include curv in
/-- **The attaching disk is a smooth closed disk**, for `0 < c ≤ 1/32`: the image of a
round closed ball of the hyperplane under a `C∞` injective immersion of the whole
hyperplane into the ambient space. -/
theorem exists_smooth_disk_attachingDisk (hd : 2 ≤ d) (j : Bool)
    (hΓ : HasReach (F.boundaryMap '' rim i j) s) {b c : ℝ} (hb : 0 < b) (hbs : b ≤ s/4)
    (hc : 0 < c) (hc1 : c ≤ 1/32) :
    ∃ r > 0, ∃ e : normalHyperplane (capAxis i j) → Ambient d,
      ContDiff ℝ ∞ e ∧ Function.Injective e ∧ (∀ v, Function.Injective (fderiv ℝ e v)) ∧
        e '' closedBall 0 r = attachingDisk F i ν hs tube j b c :=
  exists_smooth_disk_attachingDisk_of_continuation F i ν hs tube curv hd j hΓ hb hbs hc
    (exists_seedDisk_continuation F i ν hs tube curv hd j hΓ hb hbs
      (by nlinarith [sq_nonneg b]))

end ExtendibilityPaper.SectionNine.StandardMerging.InnerCap

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_seedDisk_continuation,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_diffeomorph_seedDisk_of_le,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_diffeomorph_attachingPlanar,
      ``ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_smooth_disk_attachingDisk] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_diffeomorph_attachingPlanar
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.InnerCap.exists_smooth_disk_attachingDisk
