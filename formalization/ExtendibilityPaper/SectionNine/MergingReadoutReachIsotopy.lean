import ExtendibilityPaper.Geometry.SmoothDistanceNestedComparison
import ExtendibilityPaper.Geometry.SmoothDistanceReferenceSublevel
import ExtendibilityPaper.Geometry.SmoothRoundIsotopyTransfer
import ExtendibilityPaper.Geometry.SmoothDistanceSublevel
import ExtendibilityPaper.Geometry.SmoothDiskTamePatches

/-! Relative isotopy of regularized distance sublevels of two nested compact
sets with a common reach. For `S ⊆ T ⊆ cthickening δ S` of reach `R`, width
`w ≤ R/8`, correction scale `ρ ≤ w/16384`, kernel `η ≤ ρ` and `δ ≤ 10ρ`,
compactly supported smooth ambient isotopies exchange the closed and the
strict sublevels of the two mollified distances at level `w`. Exact
roundifiability at a common center is therefore the same for both sets.
No sublevel is shown to be a disk here. -/
noncomputable section
open Set Metric MeasureTheory
open scoped ContDiff Manifold
namespace ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy
open _root_.ExtendibilityPaper.Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

private theorem budget {w ρ η : ℝ} (hw : 0 < w) (hρw : ρ ≤ w/16384) (hηρ : η ≤ ρ) :
    1/4+16*η/w+8*η/w+8*ρ/w ≤ (5/16:ℝ) := by
  have q : ρ/w ≤ 1/16384 := by
    rw [div_le_iff₀ hw]
    linarith
  have q' : η/w ≤ ρ/w := div_le_div_of_nonneg_right hηρ hw.le
  rw [show 16*η/w=16*(η/w) by ring,show 8*η/w=8*(η/w) by ring,show 8*ρ/w=8*(ρ/w) by ring]
  linarith

/-- Two nested nonempty compact sets with reach `R`, the larger inside the
closed `δ`-neighborhood of the smaller. -/
structure NestedPair (S T : Set E) (R δ : ℝ) : Prop where
  compactS : IsCompact S
  compactT : IsCompact T
  nonempty : S.Nonempty
  sub : S ⊆ T
  reachS : HasReach S R
  reachT : HasReach T R
  hδ : 0 ≤ δ
  close : T ⊆ cthickening δ S

variable {S T : Set E} {R δ : ℝ} (N : NestedPair S T R δ)
include N

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
theorem NestedPair.nonemptyT : T.Nonempty := N.nonempty.mono N.sub

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)] in
/-- The two distance functions differ by at most `δ`. -/
theorem NestedPair.infDist_gap (z : E) :
    infDist z T ≤ infDist z S ∧ infDist z S ≤ infDist z T+δ := by
  refine ⟨infDist_le_infDist_of_subset N.sub N.nonempty,?_⟩
  obtain ⟨t,ht,e⟩ := N.compactT.exists_infDist_eq_dist N.nonemptyT z
  have near := N.close ht
  rw [N.compactS.cthickening_eq_biUnion_closedBall N.hδ] at near
  obtain ⟨p,hp,htp⟩ := mem_iUnion₂.mp near
  calc infDist z S ≤ dist z p := infDist_le_dist_of_mem hp
    _ ≤ dist z t+dist t p := dist_triangle _ _ _
    _ ≤ infDist z T+δ := by rw [e]; linarith [mem_closedBall.mp htp]

variable {w ρ η : ℝ} (hw : 0 < w) (hwR : w ≤ R/8) (hρ : 0 < ρ) (hρw : ρ ≤ w/16384)
  (hη : 0 < η) (hηρ : η ≤ ρ) (hδρ : δ ≤ 10*ρ)

include hηρ hδρ in
theorem NestedPair.value_shrink (z : E) : |smoothDistance S η hη z-infDist z T| ≤ 11*ρ := by
  have e := abs_le.mp (smoothDistance_error_le S η hη z)
  have g := N.infDist_gap z
  exact abs_le.mpr ⟨by linarith,by linarith⟩

include hηρ hδρ in
theorem NestedPair.value_grow (z : E) : |smoothDistance T η hη z-infDist z S| ≤ 11*ρ := by
  have e := abs_le.mp (smoothDistance_error_le T η hη z)
  have g := N.infDist_gap z
  exact abs_le.mpr ⟨by linarith,by linarith⟩

include hρw hηρ hδρ in
/-- Level points of either mollified distance lie in both distance bands. -/
theorem NestedPair.mem_bands {z : E}
    (hz : smoothDistance S η hη z=w ∨ smoothDistance T η hη z=w) :
    z∈distanceLevelBand S w ∧ z∈distanceLevelBand T w := by
  have eS := abs_le.mp (smoothDistance_error_le S η hη z)
  have eT := abs_le.mp (smoothDistance_error_le T η hη z)
  have g := N.infDist_gap z
  rcases hz with h|h
  · exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

include hw hwR hρw hηρ hδρ in
/-- The two mollified distances have derivatives within `1/4+16η/w` on the
common band. -/
theorem NestedPair.fderiv_gap {z : E} (hzS : z∈distanceLevelBand S w)
    (hzT : z∈distanceLevelBand T w) :
    ‖fderiv ℝ (smoothDistance S η hη) z-fderiv ℝ (smoothDistance T η hη) z‖ ≤ 1/4+16*η/w := by
  apply fderiv_smoothDistance_nested_le_of_raw_gap N.compactS N.compactT R N.reachS N.reachT
    N.sub hw hwR η hη (by linarith) hzS hzT (by norm_num : (0:ℝ) ≤ 1/4)
  have g := N.infDist_gap z
  have low := hzT.1
  rw [show (1/4:ℝ)^2*infDist z T/4=infDist z T/64 by ring]
  linarith

include hw hwR hρ hρw hηρ hδρ in
theorem NestedPair.fderiv_shrink (z : E) (hz : smoothDistance S η hη z=w) :
    ‖fderiv ℝ (smoothDistance S η hη) z-fderiv ℝ (smoothDistance T ρ hρ) z‖ ≤ (5/16:ℝ) := by
  obtain ⟨hzS,hzT⟩ := N.mem_bands hρw hη hηρ hδρ (Or.inl hz)
  have e1 := N.fderiv_gap hw hwR hρw hη hηρ hδρ hzS hzT
  have e2 := fderiv_smoothDistance_error_le_on_band N.compactT R N.reachT hw hwR η hη
    (by linarith) hzT
  have e3 := fderiv_smoothDistance_error_le_on_band N.compactT R N.reachT hw hwR ρ hρ
    (by linarith) hzT
  rw [norm_sub_rev] at e3
  have t1 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (smoothDistance S η hη) z)
    (fderiv ℝ (smoothDistance T η hη) z) (fderiv ℝ (smoothDistance T ρ hρ) z)
  have t2 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (smoothDistance T η hη) z)
    (fderiv ℝ (fun y : E => infDist y T) z) (fderiv ℝ (smoothDistance T ρ hρ) z)
  linarith [budget hw hρw hηρ]

include hw hwR hρ hρw hηρ hδρ in
theorem NestedPair.fderiv_grow (z : E) (hz : smoothDistance T η hη z=w) :
    ‖fderiv ℝ (smoothDistance T η hη) z-fderiv ℝ (smoothDistance S ρ hρ) z‖ ≤ (5/16:ℝ) := by
  obtain ⟨hzS,hzT⟩ := N.mem_bands hρw hη hηρ hδρ (Or.inr hz)
  have e1 := N.fderiv_gap hw hwR hρw hη hηρ hδρ hzS hzT
  rw [norm_sub_rev] at e1
  have e2 := fderiv_smoothDistance_error_le_on_band N.compactS R N.reachS hw hwR η hη
    (by linarith) hzS
  have e3 := fderiv_smoothDistance_error_le_on_band N.compactS R N.reachS hw hwR ρ hρ
    (by linarith) hzS
  rw [norm_sub_rev] at e3
  have t1 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (smoothDistance T η hη) z)
    (fderiv ℝ (smoothDistance S η hη) z) (fderiv ℝ (smoothDistance S ρ hρ) z)
  have t2 := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ (smoothDistance S η hη) z)
    (fderiv ℝ (fun y : E => infDist y S) z) (fderiv ℝ (smoothDistance S ρ hρ) z)
  linarith [budget hw hρw hηρ]

include hw hwR hρ hρw hηρ hδρ in
/-- **Shrinking isotopy.** A smooth ambient isotopy, the identity at time
zero and outside the closed `2w`-neighborhood of the larger set, whose
time-one map sends the closed and strict sublevels of the larger set onto
those of the smaller set. -/
theorem NestedPair.exists_isotopy_shrink :
    ∃ I : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun p : ℝ × E => I p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => (I p.1).symm p.2) ∧ (∀ z, I 0 z=z) ∧
      (∀ u z, z∉cthickening (2*w) T → I u z=z) ∧
      I 1 '' smoothDistanceSublevel T w η hη=smoothDistanceSublevel S w η hη ∧
      I 1 '' {z | smoothDistance T η hη z < w}={z | smoothDistance S η hη z < w} :=
  ⟨SmoothDistanceReference.isotopy N.compactT N.nonemptyT R N.reachT hw hwR hρ hρw hη hηρ
      (contDiff_smoothDistance S η hη) (N.value_shrink hη hηρ hδρ)
      (N.fderiv_shrink hw hwR hρ hρw hη hηρ hδρ),
    SmoothDistanceReference.contDiff_isotopy _ _ _ _ _ _ _ _ _ _ _ _ _,
    SmoothDistanceReference.contDiff_isotopy_symm _ _ _ _ _ _ _ _ _ _ _ _ _,
    SmoothDistanceReference.isotopy_zero _ _ _ _ _ _ _ _ _ _ _ _ _,
    fun u _ hz => SmoothDistanceReference.isotopy_fixed_outside_patch _ _ _ _ _ _ _ _ _ _ _ _ _ u hz,
    SmoothDistanceReference.isotopy_one_image_sublevel _ _ _ _ _ _ _ _ _ _ _ _ _,
    SmoothDistanceReference.isotopy_one_image_strictSublevel _ _ _ _ _ _ _ _ _ _ _ _ _⟩

include hw hwR hρ hρw hηρ hδρ in
/-- **Growing isotopy.** The same from the smaller set to the larger one,
with support in the closed `2w`-neighborhood of the smaller set. -/
theorem NestedPair.exists_isotopy_grow :
    ∃ I : ℝ → E ≃ₘ[ℝ] E, ContDiff ℝ ∞ (fun p : ℝ × E => I p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × E => (I p.1).symm p.2) ∧ (∀ z, I 0 z=z) ∧
      (∀ u z, z∉cthickening (2*w) S → I u z=z) ∧
      I 1 '' smoothDistanceSublevel S w η hη=smoothDistanceSublevel T w η hη ∧
      I 1 '' {z | smoothDistance S η hη z < w}={z | smoothDistance T η hη z < w} :=
  ⟨SmoothDistanceReference.isotopy N.compactS N.nonempty R N.reachS hw hwR hρ hρw hη hηρ
      (contDiff_smoothDistance T η hη) (N.value_grow hη hηρ hδρ)
      (N.fderiv_grow hw hwR hρ hρw hη hηρ hδρ),
    SmoothDistanceReference.contDiff_isotopy _ _ _ _ _ _ _ _ _ _ _ _ _,
    SmoothDistanceReference.contDiff_isotopy_symm _ _ _ _ _ _ _ _ _ _ _ _ _,
    SmoothDistanceReference.isotopy_zero _ _ _ _ _ _ _ _ _ _ _ _ _,
    fun u _ hz => SmoothDistanceReference.isotopy_fixed_outside_patch _ _ _ _ _ _ _ _ _ _ _ _ _ u hz,
    SmoothDistanceReference.isotopy_one_image_sublevel _ _ _ _ _ _ _ _ _ _ _ _ _,
    SmoothDistanceReference.isotopy_one_image_strictSublevel _ _ _ _ _ _ _ _ _ _ _ _ _⟩

include hw hwR hρ hρw hηρ hδρ in
/-- **Transport of roundifiability.** The closed and strict sublevels of
the two sets are exactly roundifiable at the same center, or neither is. -/
theorem NestedPair.roundifiable_iff (c : E) :
    SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel S w η hη)
        {z | smoothDistance S η hη z < w} c ↔
      SmoothRoundIsotopy.Roundifiable (smoothDistanceSublevel T w η hη)
        {z | smoothDistance T η hη z < w} c := by
  constructor
  · intro round
    obtain ⟨I,smooth,-,zero,fixed,closed,strict⟩ :=
      N.exists_isotopy_grow hw hwR hρ hρw hη hηρ hδρ
    exact SmoothRoundIsotopy.of_image round I smooth zero (N.compactS.cthickening (r:=2*w))
      fixed closed strict
  · intro round
    obtain ⟨I,smooth,-,zero,fixed,closed,strict⟩ :=
      N.exists_isotopy_shrink hw hwR hρ hρw hη hηρ hδρ
    exact SmoothRoundIsotopy.of_image round I smooth zero (N.compactT.cthickening (r:=2*w))
      fixed closed strict

end ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy.NestedPair.exists_isotopy_shrink
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy.NestedPair.exists_isotopy_grow
#print axioms ExtendibilityPaper.SectionNine.StandardMerging.ReachIsotopy.NestedPair.roundifiable_iff
