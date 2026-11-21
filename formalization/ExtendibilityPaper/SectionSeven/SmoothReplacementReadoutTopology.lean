import ExtendibilityPaper.SectionSeven.SmoothReplacementReadoutTopologyPush
import ExtendibilityPaper.Geometry.SmoothDiskPatchNeighborhoodBall
import ExtendibilityPaper.Geometry.SmoothDiskOpenNeighborhood
import ExtendibilityPaper.Geometry.NormalizedReplacementComparison
import ExtendibilityPaper.Geometry.RawRecipeSmoothReplacement

/-!
# The readout regions `BC` and `CD` of Proposition `prop:smooth-replacement`

For a smooth disk `F` with tame boundary of radius `R`, marked equator of
reach `R`, and every thickness `0 < a < R`, the literal regions
`BC = thickening a F.image \ thickening a (F.upperPatch i)` and
`CD = thickening a F.image \ thickening a (F.lowerPatch i)` of the
configuration `F.configuration i a` satisfy the following.

* The closure of each is homeomorphic to the closed unit ball.
* The interior of each is `thickening a F.image` minus the closed
  `a`-neighbourhood of the removed patch, and is homeomorphic to the open
  unit ball. It is also the interior of the closure.
* The literal region is neither closed nor open, and it is not homeomorphic
  to the closed unit ball. Beyond its interior it retains exactly the points
  of the open support at distance `a` from the removed patch; from its
  closure it omits exactly the outward parallel face over the other
  hemisphere (`SmoothDiskRecipeAttachmentFace`).

The ambient dimension is any `d ≥ 1`. The statements are then specialized to
the normalized replacement disk at every thickness `a ≤ c*t` and to the
uniform replacement of every standard recipe. The printed clause of the
proposition is correct for the closures and for the interiors; it is not
correct for the literal half-open sets read as closed balls.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Metric Topology
open scoped ContDiff Manifold InnerProductSpace

namespace ExtendibilityPaper.SectionSeven.ReadoutTopology
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall Geometry.MicroRecipe ReadoutPush

/-! ### The removed set at a general pole is neither closed nor open -/

section Pole
variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d)
variable (normal : F.toImmersedRegion.UnitNormal) (n : Ambient d) (hn : ‖n‖ = 1)
variable {R : ℝ} (hR : 0 < R)
variable (hTube : InjOn (WorkingCollar.normalTube F.toImmersedRegion normal)
  (univ ×ˢ Ioo (-R) R))
variable {a : ℝ} (ha : 0 < a) (haR : a < R)
include normal hR hTube ha haR

/-- The outward parallel point over the opposite pole is a limit point that
the literal region omits. -/
theorem sdiff_not_isClosed :
    ¬IsClosed (thickening a F.image \ thickening a (patch F n hn)) := by
  intro hcl
  have hne : F.image.Nonempty := F.interior_image_nonempty.mono interior_subset
  let ξ : Boundary d := ⟨-n, by simp [hn]⟩
  have hξ : ⟪n, ξ.val⟫_ℝ ≤ 0 := by
    change ⟪n, -n⟫_ℝ ≤ 0
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hn]
    norm_num
  have hmem := outerBoundaryMap_mem_carvedRegion F normal n hn hR hTube ha haR hξ
  unfold carvedRegion at hmem
  rw [hcl.closure_eq] at hmem
  have hK := hmem.1
  rw [outerBoundaryMap_eq_normalRay, mem_thickening_iff_infDist_lt hne,
    F.infDist_image_normalRay normal hR hTube ξ a (by rw [abs_of_pos ha]; exact haR)] at hK
  exact absurd hK (not_lt.mpr (le_max_right _ _))

/-- The inward parallel point under the pole belongs to the literal region
and is at distance exactly `a` from the removed patch. -/
theorem sdiff_not_isOpen :
    ¬IsOpen (thickening a F.image \ thickening a (patch F n hn)) := by
  intro hop
  let ξ : Boundary d := ⟨n, by simp [hn]⟩
  set z := F.normalRay (F.outwardNormal normal hR hTube) ξ (-a) with hz
  have habs : |(-a)| < R := by
    rw [abs_neg, abs_of_pos ha]
    exact haR
  have hzK : z ∈ interior F.image :=
    F.outwardNormal_negative_mem_interior normal hR hTube ξ ⟨by linarith, by linarith⟩
  have hd : dist z (F.boundaryMap ξ) = a := by
    have h := F.toImmersedRegion.normalTube_dist (F.outwardNormal normal hR hTube) ξ (-a)
    rw [abs_neg, abs_of_pos ha] at h
    exact h
  have hbm : F.boundaryMap ξ ∈ patch F n hn := by
    rw [patch_eq_image]
    refine ⟨ξ, ?_, rfl⟩
    change 0 ≤ ⟪n, n⟫_ℝ
    rw [real_inner_self_eq_norm_sq, hn]
    norm_num
  have hzP : z ∉ thickening a (patch F n hn) := by
    intro h
    obtain ⟨p, hp, hlt⟩ := mem_thickening_iff.mp h
    rw [patch_eq_image] at hp
    obtain ⟨u, _, rfl⟩ := hp
    have hnear := F.toImmersedRegion.normalTube_isNearest (F.outwardNormal normal hR hTube)
      (F.outwardNormal_normalTube_injOn normal hR hTube) ξ (-a) habs u
    change dist z (F.boundaryMap ξ) ≤ dist z (F.boundaryMap u) at hnear
    linarith
  have hzV : z ∈ thickening a F.image \ thickening a (patch F n hn) :=
    ⟨self_subset_thickening ha _ (interior_subset hzK), hzP⟩
  have hint : z ∈ interior (carvedRegion F n hn a) := by
    apply interior_mono (subset_closure (s := thickening a F.image \ thickening a (patch F n hn)))
    rw [hop.interior_eq]
    exact hzV
  rw [interior_carvedRegion F normal n hn hTube ha haR] at hint
  exact hint.2 (mem_cthickening_of_dist_le z (F.boundaryMap ξ) a _ hbm hd.le)

end Pole

/-- A subset that is not closed is not homeomorphic to the closed unit ball. -/
theorem not_closedBall_homeomorph_of_not_isClosed {d : ℕ} {S : Set (Ambient d)}
    (hS : ¬IsClosed S) : ¬Nonempty (closedBall (0 : Ambient d) 1 ≃ₜ S) := by
  rintro ⟨h⟩
  have : CompactSpace (closedBall (0 : Ambient d) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have : CompactSpace S := h.compactSpace
  exact hS (isCompact_iff_compactSpace.mpr inferInstance).isClosed

/-! ### The two readout regions of a tame disk -/

variable {d : ℕ} [NeZero d] (F : SmoothDiskEmbedding d) (i : Fin d)

omit [NeZero d] in
theorem norm_pole : ‖(EuclideanSpace.single i (1 : ℝ) : Ambient d)‖ = 1 := by simp

omit [NeZero d] in
theorem norm_neg_pole : ‖-(EuclideanSpace.single i (1 : ℝ) : Ambient d)‖ = 1 := by simp

theorem patch_upper :
    patch F (EuclideanSpace.single i 1) (norm_pole i) = F.upperPatch i :=
  F.stereographic_upperPatch_eq i

theorem patch_lower :
    patch F (-EuclideanSpace.single i 1) (norm_neg_pole i) = F.lowerPatch i :=
  F.stereographic_lowerPatch_eq i

variable {a : ℝ}

/-- The literal `BC` in terms of the upper patch. -/
theorem output_eq (ha : 0 < a) :
    (F.configuration i a).output =
      thickening a F.image \ thickening a (patch F (EuclideanSpace.single i 1) (norm_pole i)) := by
  rw [patch_upper]
  exact F.configuration_output_eq_thickening_sdiff i ha

/-- The literal `CD` in terms of the lower patch. -/
theorem CD_eq (ha : 0 < a) :
    (F.configuration i a).C ∪ (F.configuration i a).D =
      thickening a F.image \
        thickening a (patch F (-EuclideanSpace.single i 1) (norm_neg_pole i)) := by
  rw [patch_lower]
  exact F.configuration_CD_eq_thickening_sdiff i ha

theorem closure_output_eq (ha : 0 < a) :
    closure (F.configuration i a).output =
      carvedRegion F (EuclideanSpace.single i 1) (norm_pole i) a := by
  rw [output_eq F i ha]
  rfl

theorem closure_CD_eq (ha : 0 < a) :
    closure ((F.configuration i a).C ∪ (F.configuration i a).D) =
      carvedRegion F (-EuclideanSpace.single i 1) (norm_neg_pole i) a := by
  rw [CD_eq F i ha]
  rfl

/-- Beyond its interior the literal `BC` retains exactly the points of the
open support at distance `a` from the upper patch. -/
theorem output_sdiff_interior (ha : 0 < a) :
    (F.configuration i a).output \ (thickening a F.image \ cthickening a (F.upperPatch i)) =
      thickening a F.image ∩ (cthickening a (F.upperPatch i) \ thickening a (F.upperPatch i)) := by
  rw [F.configuration_output_eq_thickening_sdiff i ha]
  ext x
  simp only [mem_sdiff, mem_inter_iff]
  tauto

/-- Beyond its interior the literal `CD` retains exactly the points of the
open support at distance `a` from the lower patch. -/
theorem CD_sdiff_interior (ha : 0 < a) :
    ((F.configuration i a).C ∪ (F.configuration i a).D) \
        (thickening a F.image \ cthickening a (F.lowerPatch i)) =
      thickening a F.image ∩ (cthickening a (F.lowerPatch i) \ thickening a (F.lowerPatch i)) := by
  rw [F.configuration_CD_eq_thickening_sdiff i ha]
  ext x
  simp only [mem_sdiff, mem_inter_iff]
  tauto

variable {R : ℝ} (htame : F.IsTameBoundary R) (hΓ : HasReach (F.equator i) R)
variable (ha : 0 < a) (haR : a < R)

include htame hΓ in
theorem patch_upper_hasReach :
    HasReach (patch F (EuclideanSpace.single i 1) (norm_pole i)) R := by
  rw [patch_upper]
  exact F.upperPatch_hasReach i htame hΓ

include htame hΓ in
theorem patch_lower_hasReach :
    HasReach (patch F (-EuclideanSpace.single i 1) (norm_neg_pole i)) R := by
  rw [patch_lower]
  exact F.lowerPatch_hasReach i htame hΓ

/-- The closure of `BC` is a closed ball of the ambient dimension. -/
def closureOutputBallHomeomorph :
    closedBall (0 : Ambient d) 1 ≃ₜ closure (F.configuration i a).output :=
  (F.outerNeighborhoodBallHomeomorph htame.2.choose htame.1 htame.2.choose_spec.2 ha.le haR).trans
    ((carvedRegionHomeomorph F htame.2.choose (EuclideanSpace.single i 1) (norm_pole i) htame.1
      htame.2.choose_spec.2 htame.2.choose_spec.1 (patch_upper_hasReach F i htame hΓ) ha haR).trans
      (Homeomorph.setCongr (closure_output_eq F i ha).symm))

/-- The closure of `CD` is a closed ball of the ambient dimension. -/
def closureCDBallHomeomorph :
    closedBall (0 : Ambient d) 1 ≃ₜ
      closure ((F.configuration i a).C ∪ (F.configuration i a).D) :=
  (F.outerNeighborhoodBallHomeomorph htame.2.choose htame.1 htame.2.choose_spec.2 ha.le haR).trans
    ((carvedRegionHomeomorph F htame.2.choose (-EuclideanSpace.single i 1) (norm_neg_pole i)
      htame.1 htame.2.choose_spec.2 htame.2.choose_spec.1 (patch_lower_hasReach F i htame hΓ)
      ha haR).trans (Homeomorph.setCongr (closure_CD_eq F i ha).symm))

include htame ha haR in
/-- The interior of the closure of `BC`. -/
theorem interior_closure_output :
    interior (closure (F.configuration i a).output) =
      thickening a F.image \ cthickening a (F.upperPatch i) := by
  rw [closure_output_eq F i ha, interior_carvedRegion F htame.2.choose
    (EuclideanSpace.single i 1) (norm_pole i) htame.2.choose_spec.2 ha haR, patch_upper]

include htame ha haR in
/-- The interior of the closure of `CD`. -/
theorem interior_closure_CD :
    interior (closure ((F.configuration i a).C ∪ (F.configuration i a).D)) =
      thickening a F.image \ cthickening a (F.lowerPatch i) := by
  rw [closure_CD_eq F i ha, interior_carvedRegion F htame.2.choose
    (-EuclideanSpace.single i 1) (norm_neg_pole i) htame.2.choose_spec.2 ha haR, patch_lower]

include htame ha haR in
/-- The literal `BC` has the same interior as its closure. -/
theorem interior_output :
    interior (F.configuration i a).output =
      thickening a F.image \ cthickening a (F.upperPatch i) := by
  apply Subset.antisymm
  · rw [← interior_closure_output F i htame ha haR]
    exact interior_mono subset_closure
  · apply interior_maximal _ (isOpen_thickening.sdiff isClosed_cthickening)
    rw [F.configuration_output_eq_thickening_sdiff i ha]
    exact fun z hz => ⟨hz.1, fun h => hz.2 (thickening_subset_cthickening a _ h)⟩

include htame ha haR in
/-- The literal `CD` has the same interior as its closure. -/
theorem interior_CD :
    interior ((F.configuration i a).C ∪ (F.configuration i a).D) =
      thickening a F.image \ cthickening a (F.lowerPatch i) := by
  apply Subset.antisymm
  · rw [← interior_closure_CD F i htame ha haR]
    exact interior_mono subset_closure
  · apply interior_maximal _ (isOpen_thickening.sdiff isClosed_cthickening)
    rw [F.configuration_CD_eq_thickening_sdiff i ha]
    exact fun z hz => ⟨hz.1, fun h => hz.2 (thickening_subset_cthickening a _ h)⟩

/-- The interior of `BC` is an open ball of the ambient dimension. -/
def interiorOutputBallHomeomorph :
    ball (0 : Ambient d) 1 ≃ₜ interior (F.configuration i a).output :=
  (F.openNeighborhoodBallHomeomorph htame.2.choose htame.1 htame.2.choose_spec.2 ha haR).trans
    ((carvedInteriorHomeomorph F htame.2.choose (EuclideanSpace.single i 1) (norm_pole i) htame.1
      htame.2.choose_spec.2 htame.2.choose_spec.1 (patch_upper_hasReach F i htame hΓ) ha haR).trans
      (Homeomorph.setCongr (by rw [interior_output F i htame ha haR, patch_upper])))

/-- The interior of `CD` is an open ball of the ambient dimension. -/
def interiorCDBallHomeomorph :
    ball (0 : Ambient d) 1 ≃ₜ
      interior ((F.configuration i a).C ∪ (F.configuration i a).D) :=
  (F.openNeighborhoodBallHomeomorph htame.2.choose htame.1 htame.2.choose_spec.2 ha haR).trans
    ((carvedInteriorHomeomorph F htame.2.choose (-EuclideanSpace.single i 1) (norm_neg_pole i)
      htame.1 htame.2.choose_spec.2 htame.2.choose_spec.1 (patch_lower_hasReach F i htame hΓ)
      ha haR).trans (Homeomorph.setCongr (by rw [interior_CD F i htame ha haR, patch_lower])))

include htame ha haR in
theorem output_not_isClosed : ¬IsClosed (F.configuration i a).output := by
  rw [output_eq F i ha]
  exact sdiff_not_isClosed F htame.2.choose _ (norm_pole i) htame.1 htame.2.choose_spec.2 ha haR

include htame ha haR in
theorem CD_not_isClosed :
    ¬IsClosed ((F.configuration i a).C ∪ (F.configuration i a).D) := by
  rw [CD_eq F i ha]
  exact sdiff_not_isClosed F htame.2.choose _ (norm_neg_pole i) htame.1 htame.2.choose_spec.2
    ha haR

include htame ha haR in
theorem output_not_isOpen : ¬IsOpen (F.configuration i a).output := by
  rw [output_eq F i ha]
  exact sdiff_not_isOpen F htame.2.choose _ (norm_pole i) htame.1 htame.2.choose_spec.2 ha haR

include htame ha haR in
theorem CD_not_isOpen :
    ¬IsOpen ((F.configuration i a).C ∪ (F.configuration i a).D) := by
  rw [CD_eq F i ha]
  exact sdiff_not_isOpen F htame.2.choose _ (norm_neg_pole i) htame.1 htame.2.choose_spec.2
    ha haR

include htame hΓ ha haR in
/-- The topology of the two readout regions of a tame disk with tame
equator, at every thickness below the tame radius. -/
theorem readout_topology :
    Nonempty (closedBall (0 : Ambient d) 1 ≃ₜ closure (F.configuration i a).output) ∧
    Nonempty (closedBall (0 : Ambient d) 1 ≃ₜ
      closure ((F.configuration i a).C ∪ (F.configuration i a).D)) ∧
    Nonempty (ball (0 : Ambient d) 1 ≃ₜ interior (F.configuration i a).output) ∧
    Nonempty (ball (0 : Ambient d) 1 ≃ₜ
      interior ((F.configuration i a).C ∪ (F.configuration i a).D)) ∧
    interior (F.configuration i a).output =
      thickening a F.image \ cthickening a (F.upperPatch i) ∧
    interior ((F.configuration i a).C ∪ (F.configuration i a).D) =
      thickening a F.image \ cthickening a (F.lowerPatch i) ∧
    interior (closure (F.configuration i a).output) = interior (F.configuration i a).output ∧
    interior (closure ((F.configuration i a).C ∪ (F.configuration i a).D)) =
      interior ((F.configuration i a).C ∪ (F.configuration i a).D) :=
  ⟨⟨closureOutputBallHomeomorph F i htame hΓ ha haR⟩,
    ⟨closureCDBallHomeomorph F i htame hΓ ha haR⟩,
    ⟨interiorOutputBallHomeomorph F i htame hΓ ha haR⟩,
    ⟨interiorCDBallHomeomorph F i htame hΓ ha haR⟩,
    interior_output F i htame ha haR, interior_CD F i htame ha haR,
    (interior_closure_output F i htame ha haR).trans (interior_output F i htame ha haR).symm,
    (interior_closure_CD F i htame ha haR).trans (interior_CD F i htame ha haR).symm⟩

include htame ha haR in
/-- The literal half-open regions are not closed balls: each is neither
closed nor open, and neither is homeomorphic to the closed unit ball. -/
theorem literal_readout_not_ball :
    ¬IsClosed (F.configuration i a).output ∧ ¬IsOpen (F.configuration i a).output ∧
    ¬IsClosed ((F.configuration i a).C ∪ (F.configuration i a).D) ∧
    ¬IsOpen ((F.configuration i a).C ∪ (F.configuration i a).D) ∧
    ¬Nonempty (closedBall (0 : Ambient d) 1 ≃ₜ (F.configuration i a).output) ∧
    ¬Nonempty (closedBall (0 : Ambient d) 1 ≃ₜ
      ↥((F.configuration i a).C ∪ (F.configuration i a).D)) :=
  ⟨output_not_isClosed F i htame ha haR, output_not_isOpen F i htame ha haR,
    CD_not_isClosed F i htame ha haR, CD_not_isOpen F i htame ha haR,
    not_closedBall_homeomorph_of_not_isClosed (output_not_isClosed F i htame ha haR),
    not_closedBall_homeomorph_of_not_isClosed (CD_not_isClosed F i htame ha haR)⟩

end ExtendibilityPaper.SectionSeven.ReadoutTopology

/-! ### The replacement of Proposition `prop:smooth-replacement` -/

namespace ExtendibilityPaper.SectionSeven.ReadoutTopology
open _root_.ExtendibilityPaper.Geometry Geometry.RoundBall Geometry.MicroRecipe
  Geometry.SmoothedRoundedLens Geometry.NormalizedSmoothReplacement

section Normalized
variable (d : ℕ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)

/-- For the normalized replacement disk and every thickness in the window of
the proposition, the closures of `BC` and `CD` are closed balls and their
interiors are open balls, in every ambient dimension `d+1`. -/
theorem replacement_readout_topology {a : ℝ} (ha : 0 < a)
    (hat : a ≤ smoothedReplacementConstant d*t) :
    Nonempty (closedBall (0 : Ambient (d+1)) 1 ≃ₜ closure
      ((replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder).configuration
        (Fin.last d) a).output) ∧
    Nonempty (closedBall (0 : Ambient (d+1)) 1 ≃ₜ closure
      (((replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder).configuration
        (Fin.last d) a).C ∪
       ((replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder).configuration
        (Fin.last d) a).D)) ∧
    Nonempty (ball (0 : Ambient (d+1)) 1 ≃ₜ interior
      ((replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder).configuration
        (Fin.last d) a).output) ∧
    Nonempty (ball (0 : Ambient (d+1)) 1 ≃ₜ interior
      (((replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder).configuration
        (Fin.last d) a).C ∪
       ((replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder).configuration
        (Fin.last d) a).D)) := by
  have hpos := mul_pos (smoothedReplacementConstant_pos d) ht
  have h := readout_topology (replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder)
    (Fin.last d) (replacementDiskEmbedding_isTameBoundary d t ht ht1 f g hf hg hfg horder)
    (replacementDiskEmbedding_equator_hasReach d t ht ht1 f g hf hg hfg horder) ha
    (by linarith : a < 2*smoothedReplacementConstant d*t)
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- For the same disk and thicknesses the literal half-open regions are
neither closed nor open, and not homeomorphic to the closed unit ball. -/
theorem replacement_literal_readout_not_ball {a : ℝ} (ha : 0 < a)
    (hat : a ≤ smoothedReplacementConstant d*t) :
    ¬IsClosed ((replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder).configuration
        (Fin.last d) a).output ∧
    ¬IsOpen ((replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder).configuration
        (Fin.last d) a).output ∧
    ¬Nonempty (closedBall (0 : Ambient (d+1)) 1 ≃ₜ
      ((replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder).configuration
        (Fin.last d) a).output) := by
  have hpos := mul_pos (smoothedReplacementConstant_pos d) ht
  have h := literal_readout_not_ball (replacementDiskEmbedding d t ht ht1 f g hf hg hfg horder)
    (Fin.last d) (replacementDiskEmbedding_isTameBoundary d t ht ht1 f g hf hg hfg horder) ha
    (by linarith : a < 2*smoothedReplacementConstant d*t)
  exact ⟨h.1, h.2.1, h.2.2.2.2.1⟩

end Normalized

/-- The uniform replacement of every standard recipe, with the four ball
clauses of the proposition in the form that is true: `C` is a closed ball,
the support is an open ball, and the closures of `BC` and `CD` are closed
balls whose interiors are open balls. The constant and the disk are those of
`exists_uniform_rawRecipe_smoothReplacement`. -/
theorem exists_uniform_rawRecipe_smoothReplacement_readout (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (r₀ r₁ : ℝ)
      (p : StandardNearIdentityRecipe (Ambient d) (Ambient (d+1)) r₀ r₁),
      r₀ ≤ r₁/6 → ∃ F : SmoothDiskEmbedding (d+1),
        F.IsTameBoundary (2*c*r₀) ∧ HasReach (F.equator (Fin.last d)) (2*c*r₀) ∧
        ∀ b, 0 < b → b ≤ c*r₀ →
          Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
          Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) b).C) ∧
          Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) b).support) ∧
          Nonempty (closedBall (0 : Ambient (d+1)) 1 ≃ₜ
            closure (F.configuration (Fin.last d) b).output) ∧
          Nonempty (closedBall (0 : Ambient (d+1)) 1 ≃ₜ
            closure ((F.configuration (Fin.last d) b).C ∪ (F.configuration (Fin.last d) b).D)) ∧
          Nonempty (ball (0 : Ambient (d+1)) 1 ≃ₜ
            interior (F.configuration (Fin.last d) b).output) ∧
          Nonempty (ball (0 : Ambient (d+1)) 1 ≃ₜ
            interior ((F.configuration (Fin.last d) b).C ∪
              (F.configuration (Fin.last d) b).D)) := by
  obtain ⟨c, hc, h⟩ := exists_uniform_rawRecipe_smoothReplacement d
  refine ⟨c, hc, fun r₀ r₁ p hr => ?_⟩
  obtain ⟨F, htame, hΓ, hall⟩ := h r₀ r₁ p hr
  refine ⟨F, htame, hΓ, fun b hb hbc => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hall b hb hbc
  have hlt : b < 2*c*r₀ := by nlinarith
  have ht := readout_topology F (Fin.last d) htame hΓ hb hlt
  exact ⟨h₁, h₂, h₃, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩

end ExtendibilityPaper.SectionSeven.ReadoutTopology

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.sdiff_not_isClosed,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.sdiff_not_isOpen,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.closureOutputBallHomeomorph,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.closureCDBallHomeomorph,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.interiorOutputBallHomeomorph,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.interiorCDBallHomeomorph,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.interior_closure_output,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.interior_closure_CD,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.interior_output,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.interior_CD,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.output_sdiff_interior,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.CD_sdiff_interior,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.readout_topology,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.literal_readout_not_ball,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.replacement_readout_topology,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.replacement_literal_readout_not_ball,
      ``ExtendibilityPaper.SectionSeven.ReadoutTopology.exists_uniform_rawRecipe_smoothReplacement_readout] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
