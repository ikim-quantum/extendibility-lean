import ExtendibilityPaper.SectionNine.MergingReadoutSeedPath
import ExtendibilityPaper.Geometry.SmoothDistanceLevelPropagation
import ExtendibilityPaper.Geometry.SmoothDistanceKernelSublevel

/-! Where a uniform bound enters the readout seed. Roundifiability of the
regularized neighborhood of a set of reach `R` at any small width and
kernel gives it at every width up to `R/8` and kernel up to `w/1024`.
Hence a reach path may have a reach that depends on the physical sphere:
only its final set needs the working reach. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout
variable {d : ℕ} [NeZero d]

/-- **From a small seed to the working width.** -/
theorem roundifiable_of_small_seed {A : Set (Ambient d)} (hA : IsCompact A) (hne : A.Nonempty)
    {R v w η σ : ℝ} (reach : HasReach A R) (hv : 0 < v) (hvw : v ≤ w) (hwR : w ≤ R/8)
    (hη : 0 < η) (hηv : η ≤ v/32768) (hσ : 0 < σ) (hσw : σ ≤ w/1024) (hησ : η ≤ σ/32)
    {c : Ambient d}
    (seed : SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel A v η hη)
      {z | smoothDistance A η hη z < v} c) :
    SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel A w σ hσ)
      {z | smoothDistance A σ hσ z < w} c :=
  SmoothDistanceKernel.roundifiable hA hne R reach (hv.trans_le hvw) hwR hσ hσw hη hησ
    (SmoothDistanceLevelShift.roundifiable_of_le hA hne R reach hv hvw hwR hη hηv seed)

/-- **The seed from a reach path of any reach.** The path has reach `R`
and starts at a disk tame at `R₀`. Its final set has reach `R₁`. Then for
every width `w ≤ R₁/8` and kernel `σ ≤ w/1024` the regularized
neighborhood of the final set is the image of a smooth disk. -/
theorem ReachPath.exists_disk_at_width {B : ℝ → Set (Ambient d)} {R R₀ R₁ L w σ : ℝ}
    (path : ReachPath B R L) (hR : 0 < R) (G : SmoothDiskEmbedding d)
    (tame : G.IsTameBoundary R₀) (start : B 0=G.image) (final : HasReach (B 1) R₁) (hw : 0 < w)
    (hwR₁ : w ≤ R₁/8) (hσ : 0 < σ) (hσw : σ ≤ w/1024) :
    ∃ D : SmoothDiskEmbedding d, D.image=smoothDistanceSublevel (B 1) w σ hσ := by
  have hR₀ := tame.1
  obtain ⟨hR₀',ν,curv,tube⟩ := id tame
  let v := min w (min (R/8) (R₀/8))
  have hv : 0 < v := lt_min hw (lt_min (by positivity) (by positivity))
  have hvw : v ≤ w := min_le_left _ _
  have hvR : v ≤ R/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hvR₀ : v ≤ R₀/8 := (min_le_right _ _).trans (min_le_right _ _)
  let η := min (v/32768) (σ/32)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηv : η ≤ v/32768 := min_le_left _ _
  obtain ⟨c,anchor⟩ := roundifiable_smoothDistanceSublevel G ν hR₀' tube hv hη hvR₀
    (by linarith) curv
  rw [←start] at anchor
  have small := (path.roundifiable_iff hv hvR hη (by linarith) c).mp anchor
  have one : (1:ℝ)∈Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  exact exists_disk_of_roundifiable (roundifiable_of_small_seed (path.compact 1 one)
    (path.nonempty 1 one) final hv hvw hwR₁ hη hηv hσ hσw (min_le_right _ _) small)

variable (F : SmoothDiskEmbedding d) (i : Fin d)

/-- **The readout disk from a reach path of any reach.** No relation
between the reach of the path and the thickness scale is assumed. -/
theorem readout_disk_of_reach_path_any {s a h m R R₀ L w σ : ℝ} (P : Physical F i s a)
    (W : Window a 0 h m) {B : ℝ → Set (Ambient d)} (path : ReachPath B R L) (hR : 0 < R)
    (G : SmoothDiskEmbedding d) (tame : G.IsTameBoundary R₀) (start : B 0=G.image)
    (finish : B 1=readoutBody F i h m) (hw : 0 < w) (hwa : w ≤ a/32768) (hσ : 0 < σ)
    (hσw : σ ≤ w/1024) :
    ∃ D : SmoothDiskEmbedding d,
      D.image=smoothDistanceSublevel (readoutBody F i h m) w σ hσ ∧
      D.IsTameBoundary (w/128) := by
  have reach : HasReach (B 1) (a/4096) := finish ▸ P.hasReach F i W
  obtain ⟨D,image⟩ := path.exists_disk_at_width hR G tame start reach hw (by linarith) hσ hσw
  rw [finish] at image
  obtain ⟨-,-,-,-,tameD,-,-⟩ := smoothed_readout_regular F i P.dim P.tame P.rims P.sep P.ha P.has
    (h:=h) (m:=m) (by linarith [W.1]) (by linarith [W.2.1]) W.2.2 hσ (by linarith : σ ≤ w/64)
    hw hwa
  exact ⟨D,image,tameD D image⟩

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.readout_disk_of_reach_path_any
