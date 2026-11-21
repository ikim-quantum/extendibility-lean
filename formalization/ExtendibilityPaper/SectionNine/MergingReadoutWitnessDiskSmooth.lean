import ExtendibilityPaper.SectionNine.MergingReadoutWitnessDiskMarginal
import ExtendibilityPaper.SectionNine.MergingCapDisks

/-! The smoothed readout region of Theorem 9.16. It is the closed sublevel
of the mollified distance to the physical readout region at cap height and
band clearance `h`. It contains BC and keeps its witness buffer on the
selected sheet. Reach of the physical region makes its boundary a regular
level of reach `w/128`, and any disk parametrizing it is tame there. -/
noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology Function
open scoped Manifold ContDiff
namespace ExtendibilityPaper.SectionNine.StandardMerging
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)
local notation "Γ" => F.boundaryMap '' band i

/-- The closed sublevel at width `w` of the distance to the readout region,
mollified at radius `σ`. -/
def readoutSublevel (h w σ : ℝ) (hσ : 0 < σ) : Set (Ambient d) :=
  smoothDistanceSublevel (readoutBody F i h h) w σ hσ

/-- The outward parallel face of a cap at height `h` lies in the readout
region, for every height below the tame radius. -/
theorem readoutBody_nonempty {s h : ℝ} (ht : F.IsTameBoundary s) (hh : 0 ≤ h) (hhs : h < s) :
    (readoutBody F i h h).Nonempty := by
  obtain ⟨-,ν,-,tube⟩ := ht
  let n : Boundary d := ⟨EuclideanSpace.single i 1,by simp⟩
  have hn : n∈cap i true := by norm_num [cap,n]
  let x := WorkingCollar.normalTube F.toImmersedRegion ν (n,h)
  have foot : dist x (F.boundaryMap n)=h :=
    (F.toImmersedRegion.normalTube_dist ν n h).trans (abs_of_nonneg hh)
  refine ⟨x,Or.inr (mem_cthickening_of_dist_le x _ h _ (Or.inr ⟨n,hn,rfl⟩) foot.le),?_⟩
  intro mem
  obtain ⟨_,⟨q,-,rfl⟩,close⟩ := mem_thickening_iff.mp mem
  have near := F.toImmersedRegion.normalTube_isNearest ν tube n h (by rwa [abs_of_nonneg hh]) q
  change dist x (F.boundaryMap n) ≤ dist x (F.boundaryMap q) at near
  linarith

variable {a h w σ : ℝ} (hσ : 0 < σ)

/-- The smoothed region contains BC when the height defect `a-h` is at
most `w-σ`. -/
theorem output_subset_readoutSublevel (hh : 0 < h) (hha : h ≤ a) (gap : a-h ≤ w-σ) :
    (configuration F i a).B ∪ (configuration F i a).C ⊆ readoutSublevel F i h w σ hσ :=
  (output_subset_cthickening_readoutBody F i hh hha).trans
    ((cthickening_mono gap _).trans (cthickening_subset_smoothDistanceSublevel
      (isCompact_readoutBody F i h h) w σ hσ (by linarith)))

/-- It stays within `w+σ` of the physical readout region. -/
theorem readoutSublevel_subset (hne : (readoutBody F i h h).Nonempty) :
    readoutSublevel F i h w σ hσ ⊆ cthickening (w+σ) (readoutBody F i h h) :=
  smoothDistanceSublevel_subset_cthickening (isCompact_readoutBody F i h h) hne w σ hσ

variable {ρ : ℝ}

/-- With reach `ρ` of the physical readout region and `w ≤ ρ/8`, the
smoothed region is compact, its frontier is the regular level, and that
level has reach `w/128`. -/
theorem readoutSublevel_regular (reach : HasReach (readoutBody F i h h) ρ)
    (hne : (readoutBody F i h h).Nonempty) (hw : 0 < w) (hwρ : w ≤ ρ/8) (hσw : σ ≤ w/64) :
    IsCompact (readoutSublevel F i h w σ hσ) ∧
    frontier (readoutSublevel F i h w σ hσ)={x | smoothDistance (readoutBody F i h h) σ hσ x=w} ∧
    HasReach (frontier (readoutSublevel F i h w σ hσ)) (w/128) ∧
    ∀ x∈frontier (readoutSublevel F i h w σ hσ),
      1/2 ≤ ‖fderiv ℝ (smoothDistance (readoutBody F i h h) σ hσ) x‖ := by
  have hS := isCompact_readoutBody F i h h
  have edge := frontier_smoothDistanceSublevel hS ρ reach hw hwρ σ hσ hσw
  refine ⟨isCompact_smoothDistanceSublevel hS hne w σ hσ,edge,?_,?_⟩
  · change HasReach (frontier (smoothDistanceSublevel (readoutBody F i h h) w σ hσ)) _
    rw [edge]
    exact smoothDistance_level_reach hS hne ρ reach hw hwρ σ hσ hσw
  · intro x hx
    have level : smoothDistance (readoutBody F i h h) σ hσ x=w :=
      (congrArg (fun A : Set (Ambient d) => x∈A) edge).mp hx
    exact (smoothDistance_level_regular hS ρ reach hw hwρ σ hσ hσw level).1

/-- Every smooth disk whose image is the smoothed region is tame at
radius `w/128`. -/
theorem readoutSublevel_tame (reach : HasReach (readoutBody F i h h) ρ) (hw : 0 < w)
    (hwρ : w ≤ ρ/8) (hσw : σ ≤ w/64) (D : SmoothDiskEmbedding d)
    (image : D.image=readoutSublevel F i h w σ hσ) : D.IsTameBoundary (w/128) := by
  have hS := isCompact_readoutBody F i h h
  have hreg := fun (x : Ambient d) (hx : smoothDistance (readoutBody F i h h) σ hσ x=w) =>
    smoothDistance_level_regular hS ρ reach hw hwρ σ hσ hσw hx
  apply D.isTameBoundary_of_boundary_eq_level (contDiff_smoothDistance _ σ hσ)
    (fun x hx => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hreg x hx).1)
    (D.boundaryMap_range_eq_frontier.trans (by
      rw [image]
      exact frontier_smoothDistanceSublevel hS ρ reach hw hwρ σ hσ hσw)) (by positivity)
  · intro x hx v
    have bound := (fderiv ℝ (SmoothLevel.normal (smoothDistance (readoutBody F i h h) σ hσ)) x).le_opNorm v
    have scaled := mul_le_mul_of_nonneg_right (hreg x hx).2.2 (norm_nonneg v)
    calc
      _ ≤ w/128*((32/w)*‖v‖) := mul_le_mul_of_nonneg_left (bound.trans scaled) (by positivity)
      _ = (1/4)*‖v‖ := by field_simp; ring
      _ ≤ ‖v‖ := by linarith [norm_nonneg v]
  · exact smoothDistanceLevel_normalMap_injOn hS ρ reach hw hwρ σ hσ hσw

/-- A round thin reference neighborhood propagates to the prescribed width
and kernel. The smoothed region is then the image of a smooth disk, tame
at radius `w/128`. -/
theorem readoutSublevel_disk (reach : HasReach (readoutBody F i h h) ρ)
    (hne : (readoutBody F i h h).Nonempty) (hw : 0 < w) (hwρ : w ≤ ρ/8) (hσw : σ ≤ w/1024)
    {v η : ℝ} (hv : 0 < v) (hvw : v ≤ w) (hη : 0 < η) (hηv : η ≤ v/32768) (hησ : η ≤ σ/32)
    {center : Ambient d}
    (seed : SmoothRoundIsotopy.Roundifiable {z | smoothDistance (readoutBody F i h h) η hη z ≤ v}
      {z | smoothDistance (readoutBody F i h h) η hη z<v} center) :
    ∃ D : SmoothDiskEmbedding d, D.image=readoutSublevel F i h w σ hσ ∧
      D.IsTameBoundary (w/128) := by
  have hS := isCompact_readoutBody F i h h
  have level := SmoothDistanceLevelShift.roundifiable_of_le hS hne ρ reach hv hvw hwρ hη hηv seed
  obtain ⟨_,_,round⟩ := SmoothDistanceKernel.roundifiable hS hne ρ reach hw hwρ hσ hσw hη hησ level
  obtain ⟨r,hr,_,H,_,_,_,closed,_,_⟩ := round 1 zero_lt_one
  have image : ((SmoothDiskEmbedding.round center r hr).postcompose (H 1).symm).image=
      readoutSublevel F i h w σ hσ := by
    rw [SmoothDiskEmbedding.postcompose_image,SmoothDiskEmbedding.round_image,←closed]
    exact (H 1).symm_image_image _
  exact ⟨_,image,readoutSublevel_tame F i hσ reach hw hwρ (by linarith) _ image⟩

/-- A common width in a prescribed interval for which the regular level
avoids a countable set of sites. -/
theorem exists_site_free_width (h : ℝ) {w₀ w₁ : ℝ} (hw : w₀<w₁) (sites : Set (Ambient d))
    (count : sites.Countable) :
    ∃ w∈Ioo w₀ w₁, ∀ x∈sites, smoothDistance (readoutBody F i h h) σ hσ x ≠ w := by
  obtain ⟨w,hwI,out⟩ := ((count.image (smoothDistance (readoutBody F i h h) σ hσ)).dense_compl ℝ).inter_open_nonempty
    (Ioo w₀ w₁) isOpen_Ioo (nonempty_Ioo.mpr hw)
  exact ⟨w,hwI,fun x hx eq => out ⟨x,hx,eq⟩⟩

end ExtendibilityPaper.SectionNine.StandardMerging
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.readoutBody_nonempty
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.output_subset_readoutSublevel
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.readoutSublevel_regular
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.readoutSublevel_disk
