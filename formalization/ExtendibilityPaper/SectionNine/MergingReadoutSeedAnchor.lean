import ExtendibilityPaper.SectionNine.FilledDiskExteriorAmbient
import ExtendibilityPaper.Geometry.SmoothDistanceReferenceSublevel
import ExtendibilityPaper.Geometry.SmoothDiskSmoothOuterMotion
import ExtendibilityPaper.Geometry.SmoothDiskOpenNeighborhood
import ExtendibilityPaper.Geometry.SmoothDiskSignedDistance
import ExtendibilityPaper.Geometry.SmoothDiskReach
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyTransfer
import ExtendibilityPaper.Geometry.SmoothDistanceSublevel

/-! The anchor of the readout seed. For a smooth disk tame at `R`, width
`w ≤ R/8` and kernel `η ≤ w/16384`, the closed sublevel at level `w` of the
mollified distance to the disk is exactly roundifiable, together with its
strict sublevel. The comparison function is the mollified distance blended
with the outward signed distance near the level, so its closed and strict
sublevels are the closed and open metric neighborhoods of the disk. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology Filter
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
open _root_.ExtendibilityPaper.Geometry
variable {d : ℕ} [NeZero d] (G : SmoothDiskEmbedding d) (ν : G.toImmersedRegion.UnitNormal)
  {R : ℝ} (hR : 0 < R)
  (tube : InjOn (WorkingCollar.normalTube G.toImmersedRegion ν) (univ ×ˢ Ioo (-R) R))
  {w η : ℝ} (hw : 0 < w) (hη : 0 < η)

private theorem convex_le {χ x y c : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hx : x ≤ c) (hy : y ≤ c) :
    (1-χ)*x+χ*y ≤ c := by
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr hy),mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx)]

private theorem convex_lt {χ x y c : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hx : x < c) (hy : y < c) :
    (1-χ)*x+χ*y < c := by
  rcases le_total χ (1/2) with h|h
  · nlinarith [mul_nonneg h0 (sub_pos.mpr hy).le,
      mul_pos (show 0 < 1-χ by linarith) (sub_pos.mpr hx)]
  · nlinarith [mul_pos (show 0 < χ by linarith) (sub_pos.mpr hy),
      mul_nonneg (sub_nonneg.mpr h1) (sub_pos.mpr hx).le]

private theorem convex_gt {χ x y c : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hx : c < x) (hy : c < y) :
    c < (1-χ)*x+χ*y := by
  have := convex_lt h0 h1 (neg_lt_neg hx) (neg_lt_neg hy)
  linarith

private theorem convex_ge {χ x y c : ℝ} (h0 : 0 ≤ χ) (h1 : χ ≤ 1) (hx : c ≤ x) (hy : c ≤ y) :
    c ≤ (1-χ)*x+χ*y := by
  have := convex_le h0 h1 (neg_le_neg hx) (neg_le_neg hy)
  linarith

/-- The cutoff in the value of the mollified distance: one within `w/8` of
the level, zero beyond `w/2`. -/
def cutoff (w : ℝ) (hw : 0 < w) : ContDiffBump (w : ℝ) :=
  ⟨w/8,w/2,by positivity,by linarith⟩

/-- The mollified distance, replaced near the level by the outward signed
distance. -/
def blended (z : Ambient d) : ℝ :=
  smoothDistance G.image η hη z+cutoff w hw (smoothDistance G.image η hη z)*
    (G.outwardSignedDistance ν hR tube z-smoothDistance G.image η hη z)

variable (hwR : w ≤ R/8) (hηw : η ≤ w/16384)

include hwR hηw in
/-- Where the mollified distance is within `3w/4` of the level, the point
is outside the disk, in the normal tube, and the signed distance is the
distance to the disk. -/
theorem signed_eq_infDist {z : Ambient d}
    (near : dist (smoothDistance G.image η hη z) w < 3*w/4) :
    z∈thickening R (range G.boundaryMap) ∧
      G.outwardSignedDistance ν hR tube z=infDist z G.image := by
  have err := abs_le.mp (smoothDistance_error_le G.image η hη z)
  rw [Real.dist_eq] at near
  have bounds := abs_lt.mp near
  have notK : z∉G.image := fun hz => by
    rw [infDist_zero_of_mem hz] at err
    linarith
  have hne : G.image.Nonempty := G.interior_image_nonempty.mono interior_subset
  obtain ⟨p,hp,e⟩ := exists_frontier_nearest G.isCompact_image hne
    (fun inside => notK (interior_subset inside))
  rw [←G.boundaryMap_range_eq_frontier] at hp
  have hz : z∈thickening R (range G.boundaryMap) :=
    mem_thickening_iff.mpr ⟨p,hp,by rw [←e]; linarith⟩
  refine ⟨hz,?_⟩
  have pos := (G.notMem_image_iff_outwardSignedDistance_pos ν hR tube hz).mp notK
  rw [G.infDist_image_eq_max_outwardSignedDistance ν hR tube hz,max_eq_right pos.le]

include hwR hηw in
/-- The blended function is a convex combination of the mollified distance
and the distance. -/
theorem blended_eq (z : Ambient d) :
    blended G ν hR tube hw hη z=
      (1-cutoff w hw (smoothDistance G.image η hη z))*smoothDistance G.image η hη z+
        cutoff w hw (smoothDistance G.image η hη z)*infDist z G.image := by
  by_cases zero : cutoff w hw (smoothDistance G.image η hη z)=0
  · simp only [blended,zero]
    ring
  · have near : dist (smoothDistance G.image η hη z) w < w/2 := by
      by_contra far
      exact zero ((cutoff w hw).zero_of_le_dist (not_lt.mp far))
    obtain ⟨-,e⟩ := signed_eq_infDist G ν hR tube hη hwR hηw (near.trans (by linarith))
    simp only [blended,e]
    ring

include hwR hηw in
theorem blended_value (z : Ambient d) :
    |blended G ν hR tube hw hη z-infDist z G.image| ≤ 11*η := by
  have err := abs_le.mp (smoothDistance_error_le G.image η hη z)
  have h0 := (cutoff w hw).nonneg (x:=smoothDistance G.image η hη z)
  have h1 := (cutoff w hw).le_one (x:=smoothDistance G.image η hη z)
  rw [blended_eq G ν hR tube hw hη hwR hηw z]
  refine abs_le.mpr ⟨?_,?_⟩
  · have := convex_ge (x:=smoothDistance G.image η hη z) (y:=infDist z G.image) h0 h1
      (c:=infDist z G.image-η) (by linarith) (by linarith)
    linarith
  · have := convex_le (x:=smoothDistance G.image η hη z) (y:=infDist z G.image) h0 h1
      (c:=infDist z G.image+η) (by linarith) (by linarith)
    linarith

include hwR hηw in
/-- The cutoff is one, or the mollified distance is far from the level. -/
private theorem dichotomy (z : Ambient d) :
    cutoff w hw (smoothDistance G.image η hη z)=1 ∨
      smoothDistance G.image η hη z < 7*w/8 ∨ 9*w/8 < smoothDistance G.image η hη z := by
  by_cases close : dist (smoothDistance G.image η hη z) w ≤ w/8
  · exact Or.inl ((cutoff w hw).one_of_mem_closedBall close)
  · rw [not_le,Real.dist_eq,lt_abs] at close
    rcases close with h|h
    · exact Or.inr (Or.inr (by linarith))
    · exact Or.inr (Or.inl (by linarith))

include hwR hηw in
theorem blended_le_iff (z : Ambient d) :
    blended G ν hR tube hw hη z ≤ w ↔ infDist z G.image ≤ w := by
  have err := abs_le.mp (smoothDistance_error_le G.image η hη z)
  have h0 := (cutoff w hw).nonneg (x:=smoothDistance G.image η hη z)
  have h1 := (cutoff w hw).le_one (x:=smoothDistance G.image η hη z)
  rw [blended_eq G ν hR tube hw hη hwR hηw z]
  rcases dichotomy G hw hη hwR hηw z with one|low|high
  · rw [one]
    constructor <;> intro h <;> linarith
  · exact ⟨fun _ => by linarith,fun h => convex_le h0 h1 (by linarith) h⟩
  · exact ⟨fun h => absurd h (not_le.mpr (convex_gt h0 h1 (by linarith) (by linarith))),
      fun h => by linarith⟩

include hwR hηw in
theorem blended_lt_iff (z : Ambient d) :
    blended G ν hR tube hw hη z < w ↔ infDist z G.image < w := by
  have err := abs_le.mp (smoothDistance_error_le G.image η hη z)
  have h0 := (cutoff w hw).nonneg (x:=smoothDistance G.image η hη z)
  have h1 := (cutoff w hw).le_one (x:=smoothDistance G.image η hη z)
  rw [blended_eq G ν hR tube hw hη hwR hηw z]
  rcases dichotomy G hw hη hwR hηw z with one|low|high
  · rw [one]
    constructor <;> intro h <;> linarith
  · exact ⟨fun _ => by linarith,fun h => convex_lt h0 h1 (by linarith) h⟩
  · exact ⟨fun h => absurd h (not_lt.mpr (convex_ge h0 h1 (by linarith) (by linarith))),
      fun h => by linarith⟩

variable (curv : G.toImmersedRegion.CurvatureBound ν R)

include hwR hηw curv in
theorem contDiff_blended : ContDiff ℝ ∞ (blended G ν hR tube hw hη) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have sdC : ContDiff ℝ ∞ (smoothDistance G.image η hη) := contDiff_smoothDistance _ η hη
  by_cases near : dist (smoothDistance G.image η hη z) w < 3*w/4
  · obtain ⟨hz,-⟩ := signed_eq_infDist G ν hR tube hη hwR hηw near
    have signed : ContDiffAt ℝ ∞ (G.outwardSignedDistance ν hR tube) z :=
      (G.contDiffOn_outwardSignedDistance ν hR tube curv).contDiffAt (isOpen_thickening.mem_nhds hz)
    exact sdC.contDiffAt.add
      (((cutoff w hw).contDiff.contDiffAt.comp z sdC.contDiffAt).mul (signed.sub sdC.contDiffAt))
  · have far : w/2 < dist (smoothDistance G.image η hη z) w := by linarith
    have ev : ∀ᶠ y in 𝓝 z, blended G ν hR tube hw hη y=smoothDistance G.image η hη y := by
      have away : ∀ᶠ y in 𝓝 z, w/2 < dist (smoothDistance G.image η hη y) w :=
        (sdC.continuous.dist continuous_const).continuousAt.eventually (lt_mem_nhds far)
      filter_upwards [away] with y hy
      simp only [blended]
      rw [(cutoff w hw).zero_of_le_dist hy.le,zero_mul,add_zero]
    exact sdC.contDiffAt.congr_of_eventuallyEq ev

include hwR hηw curv in
theorem blended_fderiv (z : Ambient d) (level : blended G ν hR tube hw hη z=w) :
    ‖fderiv ℝ (blended G ν hR tube hw hη) z-fderiv ℝ (smoothDistance G.image η hη) z‖ ≤
      (5/16:ℝ) := by
  have err := abs_le.mp (smoothDistance_error_le G.image η hη z)
  have val := abs_le.mp (blended_value G ν hR tube hw hη hwR hηw z)
  have sdC : ContDiff ℝ ∞ (smoothDistance G.image η hη) := contDiff_smoothDistance _ η hη
  have close : dist (smoothDistance G.image η hη z) w < w/8 := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  have ev : blended G ν hR tube hw hη=ᶠ[𝓝 z] fun y => infDist y G.image := by
    have near : ∀ᶠ y in 𝓝 z, dist (smoothDistance G.image η hη y) w < w/8 :=
      (sdC.continuous.dist continuous_const).continuousAt.eventually (gt_mem_nhds close)
    filter_upwards [near] with y hy
    obtain ⟨-,e⟩ := signed_eq_infDist G ν hR tube hη hwR hηw (hy.trans (by linarith))
    simp only [blended]
    rw [(cutoff w hw).one_of_mem_closedBall hy.le,one_mul,e]
    ring
  have band : z∈distanceLevelBand G.image w := ⟨by linarith,by linarith⟩
  have bound := fderiv_smoothDistance_error_le_on_band G.isCompact_image R
    (G.image_hasReach ⟨hR,ν,curv,tube⟩) hw hwR η hη (by linarith) band
  rw [ev.fderiv_eq,norm_sub_rev]
  have q : 8*η/w ≤ 8/16384 := by
    rw [div_le_iff₀ hw]
    linarith
  linarith

include ν hR tube hw hwR hηw curv in
/-- **The anchor.** The regularized neighborhood of a tame disk is exactly
roundifiable. -/
theorem roundifiable_smoothDistanceSublevel :
    ∃ c : Ambient d, SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel G.image w η hη)
      {z | smoothDistance G.image η hη z < w} c := by
  have hne : G.image.Nonempty := G.interior_image_nonempty.mono interior_subset
  have reach := G.image_hasReach ⟨hR,ν,curv,tube⟩
  let D := G.smoothOuterDisk ν hR tube w (by rw [abs_of_pos hw]; linarith) curv
  have img : D.image=cthickening w G.image := G.smoothOuterDisk_image ν hR tube w _ curv hw.le
  have int : interior D.image=thickening w G.image := by
    rw [img]
    exact G.interior_cthickening_image ν tube hw (by linarith)
  have closedSet : {z | blended G ν hR tube hw hη z ≤ w}=D.image := by
    rw [img,G.isCompact_image.cthickening_eq_biUnion_closedBall hw.le]
    ext z
    rw [mem_ofPred_eq,blended_le_iff G ν hR tube hw hη hwR hηw z]
    constructor
    · intro h
      obtain ⟨y,hy,e⟩ := G.isCompact_image.exists_infDist_eq_dist hne z
      exact mem_iUnion₂.mpr ⟨y,hy,mem_closedBall.mpr (e ▸ h)⟩
    · intro h
      obtain ⟨y,hy,hzy⟩ := mem_iUnion₂.mp h
      exact (infDist_le_dist_of_mem hy).trans (mem_closedBall.mp hzy)
  have strictSet : {z | blended G ν hR tube hw hη z < w}=interior D.image := by
    rw [int]
    ext z
    rw [mem_ofPred_eq,blended_lt_iff G ν hR tube hw hη hwR hηw z,mem_thickening_iff_infDist_lt hne]
  have smooth := contDiff_blended G ν hR tube hw hη hwR hηw curv
  have value := blended_value G ν hR tube hw hη hwR hηw
  have deriv := blended_fderiv G ν hR tube hw hη hwR hηw curv
  let I := SmoothDistanceReference.isotopy G.isCompact_image hne R reach hw hwR hη hηw hη le_rfl
    smooth value deriv
  have closed : I 1 '' {z | smoothDistance G.image η hη z ≤ w}=D.image :=
    (SmoothDistanceReference.isotopy_one_image_sublevel G.isCompact_image hne R reach hw hwR hη
      hηw hη le_rfl smooth value deriv).trans closedSet
  have strict : I 1 '' {z | smoothDistance G.image η hη z < w}=interior D.image :=
    (SmoothDistanceReference.isotopy_one_image_strictSublevel G.isCompact_image hne R reach hw
      hwR hη hηw hη le_rfl smooth value deriv).trans strictSet
  refine ⟨D.ambientMap 0,SmoothRoundIsotopy.of_image (FilledDiskExterior.roundifiable D)
    (fun u => (I u).symm)
    (SmoothDistanceReference.contDiff_isotopy_symm G.isCompact_image hne R reach hw hwR hη hηw hη
      le_rfl smooth value deriv) ?_ (G.isCompact_image.cthickening (r:=2*w)) ?_ ?_ ?_⟩
  · intro x
    apply (I 0).injective
    change I 0 ((I 0).symm x)=I 0 x
    rw [Diffeomorph.apply_symm_apply]
    exact (SmoothDistanceReference.isotopy_zero G.isCompact_image hne R reach hw hwR hη hηw hη
      le_rfl smooth value deriv x).symm
  · intro u x hx
    exact SmoothDistanceReference.isotopy_symm_fixed_outside_patch G.isCompact_image hne R reach
      hw hwR hη hηw hη le_rfl smooth value deriv u hx
  · change (I 1).symm '' D.image={z | smoothDistance G.image η hη z ≤ w}
    rw [←closed,(I 1).symm_image_image]
  · rw [←strict,(I 1).symm_image_image]

end ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReadoutSeed.roundifiable_smoothDistanceSublevel
