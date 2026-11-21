import ExtendibilityPaper.Geometry.SmoothDiskEmbedding

/-!
# Actual outer balls for arbitrary smooth embedded disks

Compactness bounds the physical disk about the image of its source center.
Adding the requested thickening radius and collar margin produces a real
outer ball. Its sphere and its entire outer collar band lie outside the
thickened disk. An explicit coordinate direction witnesses nonemptiness.
-/

noncomputable section
open Set Metric

namespace ExtendibilityPaper.Geometry.SmoothDiskEmbedding

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)

/-- A canonical physical center chosen from the actual embedded disk. -/
def outerBallCenter : Ambient d := F.map ⟨0,by simp⟩

theorem outerBallCenter_mem_image : F.outerBallCenter ∈ F.image :=
  ⟨⟨0,by simp⟩,rfl⟩

/-- The part of a closed outer ball outside the thickened physical disk. -/
def outerBallShell (a R : ℝ) : Set (Ambient d) :=
  closedBall F.outerBallCenter R \ thickening a F.image

theorem isCompact_outerBallShell (a R : ℝ) : IsCompact (F.outerBallShell a R) :=
  (isCompact_closedBall _ _).diff isOpen_thickening

/-- A strict inner-ball containment protects the entire closed outer band. -/
theorem outer_band_subset_outerBallShell {a R depth : ℝ}
    (hcover : thickening a F.image ⊆ ball F.outerBallCenter (R - depth)) :
    {z : Ambient d | R - depth ≤ dist z F.outerBallCenter ∧
      dist z F.outerBallCenter ≤ R} ⊆ F.outerBallShell a R := by
  intro z hz
  refine ⟨hz.2, ?_⟩
  intro hnear
  exact (not_lt_of_ge hz.1) (hcover hnear)

/-- In particular the full outer sphere lies in the shell. -/
theorem sphere_subset_outerBallShell {a R depth : ℝ} (hdepth : 0 ≤ depth)
    (hcover : thickening a F.image ⊆ ball F.outerBallCenter (R - depth)) :
    sphere F.outerBallCenter R ⊆ F.outerBallShell a R := by
  intro z hz
  apply F.outer_band_subset_outerBallShell hcover
  change dist z F.outerBallCenter = R at hz
  exact ⟨by linarith, hz.le⟩

/-- A literal unit-direction point witnesses that a positive outer sphere,
and hence a shell containing it, is nonempty. -/
theorem outerBallShell_nonempty_of_sphere_subset {a R : ℝ} (hR : 0 < R)
    (hsphere : sphere F.outerBallCenter R ⊆ F.outerBallShell a R) :
    (F.outerBallShell a R).Nonempty := by
  refine ⟨F.outerBallCenter + R • RoundBall.e0 d, hsphere ?_⟩
  change dist (F.outerBallCenter + R • RoundBall.e0 d) F.outerBallCenter = R
  simp only [dist_eq_norm, add_sub_cancel_left, norm_smul, RoundBall.norm_e0,
    mul_one, Real.norm_of_nonneg hR.le]

/-- Every raw smooth disk has an actual containing outer ball with any
prescribed nonnegative collar margin. The radius is allowed to depend on
the disk, thickening, and margin; no containing-ball hypothesis is assumed. -/
theorem exists_outerBall_with_margin {a depth : ℝ} (ha : 0 < a) (hdepth : 0 ≤ depth) :
    ∃ R : ℝ, 0 < R ∧ depth < R ∧
      thickening a F.image ⊆ ball F.outerBallCenter (R - depth) ∧
      sphere F.outerBallCenter R ⊆ F.outerBallShell a R ∧
      (F.outerBallShell a R).Nonempty ∧ IsCompact (F.outerBallShell a R) := by
  obtain ⟨K, hK, hbound⟩ := F.isCompact_image.isBounded.subset_ball_lt 0 F.outerBallCenter
  let R := K + a + depth + 1
  have hR : 0 < R := by dsimp [R]; linarith
  have hdepthR : depth < R := by dsimp [R]; linarith
  have hcover : thickening a F.image ⊆ ball F.outerBallCenter (R - depth) := by
    intro z hz
    obtain ⟨q,hq,hd⟩ := mem_thickening_iff.mp hz
    have hqbound : dist q F.outerBallCenter < K := hbound hq
    have ht := dist_triangle z q F.outerBallCenter
    change dist z F.outerBallCenter < R - depth
    dsimp [R]
    linarith
  have hsphere := F.sphere_subset_outerBallShell hdepth hcover
  exact ⟨R, hR, hdepthR, hcover, hsphere,
    F.outerBallShell_nonempty_of_sphere_subset hR hsphere, F.isCompact_outerBallShell a R⟩

end ExtendibilityPaper.Geometry.SmoothDiskEmbedding

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBallCenter,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBallCenter_mem_image,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBallShell,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.isCompact_outerBallShell,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outer_band_subset_outerBallShell,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.sphere_subset_outerBallShell,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.outerBallShell_nonempty_of_sphere_subset,
      ``ExtendibilityPaper.Geometry.SmoothDiskEmbedding.exists_outerBall_with_margin] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
