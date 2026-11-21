import ExtendibilityPaper.SectionNine.MergingReadoutSeedAnchor
import ExtendibilityPaper.SectionNine.MergingReadoutReachIsotopyFamily

/-! The readout seed from a path of bodies of positive reach. A path is a
family over the unit interval of nonempty compact sets with one reach
bound, any two of which are nested one way or the other and whose Hausdorff
distance is at most a constant times the parameter difference. Exact
roundifiability of the regularized neighborhoods is the same at both ends.
If the path starts at a tame smooth disk and ends at an asymmetric readout
region, the smoothed readout region is the image of a smooth disk, tame at
`w/128`. The existence of such a path is a hypothesis here. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
open _root_.ExtendibilityPaper.SectionNine.StandardMerging ReachIsotopy AsymmetricReadout
variable {d : ℕ} [NeZero d]

/-- A path of bodies with reach `R` and Hausdorff speed `L`. -/
structure ReachPath (B : ℝ → Set (Ambient d)) (R L : ℝ) : Prop where
  compact : ∀ t∈Icc (0:ℝ) 1, IsCompact (B t)
  nonempty : ∀ t∈Icc (0:ℝ) 1, (B t).Nonempty
  reach : ∀ t∈Icc (0:ℝ) 1, HasReach (B t) R
  speed : 0 ≤ L
  comparable : ∀ t∈Icc (0:ℝ) 1, ∀ t'∈Icc (0:ℝ) 1, t ≤ t' → B t ⊆ B t' ∨ B t' ⊆ B t
  close : ∀ t∈Icc (0:ℝ) 1, ∀ t'∈Icc (0:ℝ) 1, t ≤ t' →
    B t ⊆ cthickening (L*(t'-t)) (B t') ∧ B t' ⊆ cthickening (L*(t'-t)) (B t)

/-- **Roundifiability along a reach path.** For width `w ≤ R/8` and kernel
`η ≤ w/16384` the regularized neighborhoods of the two ends are exactly
roundifiable at the same center, or neither is. -/
theorem ReachPath.roundifiable_iff {B : ℝ → Set (Ambient d)} {R L w η : ℝ}
    (path : ReachPath B R L) (hw : 0 < w) (hwR : w ≤ R/8) (hη : 0 < η) (hηw : η ≤ w/16384)
    (c : Ambient d) :
    SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel (B 0) w η hη)
        {z | smoothDistance (B 0) η hη z < w} c ↔
      SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel (B 1) w η hη)
        {z | smoothDistance (B 1) η hη z < w} c := by
  have hL : 0 < L+1 := by linarith [path.speed]
  apply PositiveStepPropagation.propagate
    (P:=fun t => SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel (B 0) w η hη)
        {z | smoothDistance (B 0) η hη z < w} c ↔
      SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel (B t) w η hη)
        {z | smoothDistance (B t) η hη z < w} c)
    (v:=0) (w:=1) (δ:=10*η/(L+1)) zero_le_one (by positivity) Iff.rfl
  intro t ht t' ht' le small prev
  have gap : 0 ≤ t'-t := sub_nonneg.mpr le
  have bound : L*(t'-t) ≤ 10*η := by
    have := (le_div_iff₀ hL).mp small
    nlinarith [mul_nonneg path.speed gap]
  obtain ⟨c₁,c₂⟩ := path.close t ht t' ht' le
  refine prev.trans ?_
  rcases path.comparable t ht t' ht' le with sub|sub
  · have N : NestedPair (B t) (B t') R (L*(t'-t)) :=
      ⟨path.compact t ht,path.compact t' ht',path.nonempty t ht,sub,path.reach t ht,
        path.reach t' ht',mul_nonneg path.speed gap,c₂⟩
    exact N.roundifiable_iff hw hwR hη hηw hη le_rfl bound c
  · have N : NestedPair (B t') (B t) R (L*(t'-t)) :=
      ⟨path.compact t' ht',path.compact t ht,path.nonempty t' ht',sub,path.reach t' ht',
        path.reach t ht,mul_nonneg path.speed gap,c₁⟩
    exact (N.roundifiable_iff hw hwR hη hηw hη le_rfl bound c).symm

/-- A closed set that is exactly roundifiable with some open part is the
image of a smooth disk. -/
theorem exists_disk_of_roundifiable {A O : Set (Ambient d)} {c : Ambient d}
    (round : SmoothRoundIsotopy.Roundifiable A O c) : ∃ D : SmoothDiskEmbedding d, D.image=A := by
  obtain ⟨_,_,all⟩ := round
  obtain ⟨r,hr,_,H,_,_,_,closed,_,_⟩ := all 1 zero_lt_one
  refine ⟨(SmoothDiskEmbedding.round c r hr).postcompose (H 1).symm,?_⟩
  rw [SmoothDiskEmbedding.postcompose_image,SmoothDiskEmbedding.round_image,←closed]
  exact (H 1).symm_image_image _

/-- **The seed from a reach path.** A reach path from the image of a tame
smooth disk to a compact set gives a smooth disk whose image is the
regularized neighborhood of that set. -/
theorem ReachPath.exists_disk {B : ℝ → Set (Ambient d)} {R R₀ L w η : ℝ}
    (path : ReachPath B R L) (G : SmoothDiskEmbedding d) (tame : G.IsTameBoundary R₀)
    (start : B 0=G.image) (hw : 0 < w) (hwR : w ≤ R/8) (hwR₀ : w ≤ R₀/8) (hη : 0 < η)
    (hηw : η ≤ w/16384) :
    ∃ D : SmoothDiskEmbedding d, D.image=smoothDistanceSublevel (B 1) w η hη := by
  obtain ⟨hR₀,ν,curv,tube⟩ := tame
  obtain ⟨c,anchor⟩ := roundifiable_smoothDistanceSublevel G ν hR₀ tube hw hη hwR₀ hηw curv
  rw [←start] at anchor
  exact exists_disk_of_roundifiable ((path.roundifiable_iff hw hwR hη hηw c).mp anchor)

variable (F : SmoothDiskEmbedding d) (i : Fin d)

/-- **The readout disk from a reach path.** Under the physical hypotheses,
a reach path from a tame smooth disk to the asymmetric readout region at
one point of the window gives, at every point of a window with positive
margin, a smooth disk whose image is the smoothed readout region. It is
tame at `w/128`. -/
theorem readout_disk_of_reach_path {s a μ h m h₁ m₁ R R₀ L w η : ℝ} (P : Physical F i s a)
    (hμ : 0 < μ) (W : Window a μ h m) (W₁ : Window a μ h₁ m₁) {B : ℝ → Set (Ambient d)}
    (path : ReachPath B R L) (G : SmoothDiskEmbedding d) (tame : G.IsTameBoundary R₀)
    (start : B 0=G.image) (finish : B 1=readoutBody F i h m) (hw : 0 < w) (hwR : w ≤ R/8)
    (hwR₀ : w ≤ R₀/8) (hwa : w ≤ a/32768) (hη : 0 < η) (hηw : η ≤ w/16384) :
    ∃ D : SmoothDiskEmbedding d,
      D.image=smoothDistanceSublevel (readoutBody F i h₁ m₁) w η hη ∧
      D.IsTameBoundary (w/128) := by
  obtain ⟨D₀,image⟩ := path.exists_disk G tame start hw hwR hwR₀ hη hηw
  rw [finish] at image
  exact P.window_disk F i hw hwa hη hηw hη le_rfl hμ W W₁ D₀ image

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.ReachPath.roundifiable_iff
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.readout_disk_of_reach_path
