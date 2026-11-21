import ExtendibilityPaper.SectionNine.ReverseEquatorialCutPhysical
import ExtendibilityPaper.SectionNine.SeparatedEquator
import ExtendibilityPaper.Geometry.RawRecipeSmoothScaleReduction

/-! # The equatorial cut for the standard configurations of Theorem 9.13

The smooth disk chosen for an actual standard recipe carries its equatorial
cut. The existence statements below repeat the constructions of the smooth
replacement and of the separated configuration for the same disk, and add
the cut. At the selected thickness the cut stays in the core C until it is
within that thickness of the boundary, where it enters the erased region
along normal segments issuing from the equator. It never meets the
surviving B or D. -/
noncomputable section
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
open Set Metric
namespace ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe
open SmoothedRoundedLens NormalizedSmoothReplacement
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut
variable {d : ℕ} {a R : ℝ}
variable (p : StandardNearIdentityRecipe (Ambient d) (Ambient (d+1)) a R)

/-- The smooth replacement of an actual recipe together with its cut. -/
theorem exists_smoothReplacement_equatorialCut [NeZero d] (haScale : a≤p.scale) :
    ∃ F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (2*smoothedReplacementConstant d*a) ∧
      HasReach (F.equator (Fin.last d)) (2*smoothedReplacementConstant d*a) ∧
      Nonempty (EquatorialCut F (cutWidth d a) (a/16)) ∧
      ∀ b, 0<b → b≤smoothedReplacementConstant d*a →
        Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
        Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) b).C) ∧
        Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) b).support) := by
  obtain ⟨J,hJ,hf,hg,hfg,horder⟩ := p.exists_orderedIsometricRoundedLensData
  let f := p.coordinateSheet (maxFrameOfIsometry J) p.lens.lower
  let g := p.coordinateSheet (maxFrameOfIsometry J) p.lens.upper
  have ht : 0<a/p.scale := div_pos p.thickness_pos p.scale_pos
  have ht1 : a/p.scale≤1 := (div_le_one p.scale_pos).mpr haScale
  let F₀ := replacementDiskEmbedding d (a/p.scale) ht ht1 f g hf hg hfg horder
  let L := coordinateRotation J
  let F := F₀.similarity 0 p.scale p.scale_pos L
  have htame₀ := replacementDiskEmbedding_isTameBoundary d (a/p.scale) ht ht1 f g hf hg hfg horder
  have hreach₀ := replacementDiskEmbedding_equator_hasReach d (a/p.scale) ht ht1 f g hf hg hfg horder
  have hscale : p.scale*(2*smoothedReplacementConstant d*(a/p.scale))=
      2*smoothedReplacementConstant d*a := by field_simp [p.scale_pos.ne']
  refine ⟨F,?_,?_,?_,?_⟩
  · have h := SmoothDiskEmbedding.IsTameBoundary.similarity F₀ 0 p.scale p.scale_pos L htame₀
    rw [hscale] at h
    exact h
  · have h := F₀.similarity_equator_hasReach 0 p.scale p.scale_pos L (Fin.last d) hreach₀
    rw [hscale] at h
    exact h
  · have E := (replacementEquatorialCut d (a/p.scale) ht ht1 f g hf hg hfg horder).similarity
      0 p.scale p.scale_pos L
    refine ⟨E.mono ?_ ?_⟩
    · unfold cutWidth
      apply le_of_eq
      field_simp [p.scale_pos.ne']
    · apply le_of_eq
      field_simp [p.scale_pos.ne']
  · intro b hb hba
    have hb' : 0<b/p.scale := div_pos hb p.scale_pos
    have hba' : b/p.scale≤smoothedReplacementConstant d*(a/p.scale) := by
      calc
        b/p.scale ≤ (smoothedReplacementConstant d*a)/p.scale :=
          div_le_div_of_nonneg_right hba p.scale_pos.le
        _ = _ := by ring
    have hstrong := configuration_stronger d (a/p.scale) ht ht1 f g hf hg hfg horder hb' hba'
    obtain ⟨hcore,hsupport⟩ := configuration_ball_topology d (a/p.scale) ht ht1 f g hf hg hfg horder hb' hba'
    have hbscale : p.scale*(b/p.scale)=b := mul_div_cancel₀ b p.scale_pos.ne'
    refine ⟨?_,?_,?_⟩
    · constructor
      · have h := image_mono (f := p.coordinateSimilarity J) hstrong.input_subset
        rw [p.coordinateConfiguration_input J hf hg] at h
        have he := F₀.similarity_configuration_input 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
        rw [hbscale] at he
        rw [he]
        exact h
      · have h := image_mono (f := p.coordinateSimilarity J) hstrong.discarded_subset
        rw [p.coordinateConfiguration_discardedSide J hf hg] at h
        have he := F₀.similarity_configuration_discardedSide 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
        rw [hbscale] at he
        rw [he]
        exact h
      · have h := image_mono (f := p.coordinateSimilarity J) hstrong.interior_subset
        rw [p.coordinateConfiguration_C J hf hg horder] at h
        have he := F₀.similarity_configuration_C 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
        rw [hbscale] at he
        rw [he]
        exact h
      · have h := image_mono (f := p.coordinateSimilarity J) hstrong.support_subset
        rw [p.coordinateConfiguration_support J hf hg horder] at h
        have he := F₀.similarity_configuration_support 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale)
        rw [hbscale] at he
        rw [he]
        exact h
    · obtain ⟨eC⟩ := hcore
      refine ⟨(eC.trans
        (F₀.similarity_coreHomeomorph 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale))).trans
          (Homeomorph.setCongr ?_)⟩
      change (F.configuration (Fin.last d) (p.scale*(b/p.scale))).C = _
      rw [hbscale]
    · obtain ⟨eS⟩ := hsupport
      refine ⟨(eS.trans
        (F₀.similarity_supportHomeomorph 0 p.scale p.scale_pos L (Fin.last d) (b/p.scale))).trans
          (Homeomorph.setCongr ?_)⟩
      change (F.configuration (Fin.last d) (p.scale*(b/p.scale))).support = _
      rw [hbscale]

/-- The same statement on the whole thickness window of the recipe. -/
theorem exists_smoothReplacement_all_thicknesses_equatorialCut [NeZero d] :
    ∃F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (2*rawRecipeReplacementConstant d*a) ∧
      HasReach (F.equator (Fin.last d)) (2*rawRecipeReplacementConstant d*a) ∧
      Nonempty (EquatorialCut F (cutWidth d (a/3)) (a/48)) ∧
      ∀b, 0<b → b≤rawRecipeReplacementConstant d*a →
        Configuration.Stronger (F.configuration (Fin.last d) b) p.configuration ∧
        Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) b).C) ∧
        Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) b).support) := by
  obtain ⟨F,htame,hreach,⟨E⟩,hconfig⟩ :=
    p.cappedRecipe.exists_smoothReplacement_equatorialCut p.cappedRecipe_thickness_le_scale
  have hsmall : 0<2*rawRecipeReplacementConstant d*a := by
    have hc := rawRecipeReplacementConstant_pos d
    have ha := p.thickness_pos
    positivity
  have hradius : 2*rawRecipeReplacementConstant d*a≤
      2*smoothedReplacementConstant d*p.cappedThickness := by
    linarith [p.cappedReplacement_budget]
  have hthird := p.third_le_cappedThickness
  have hcoef := smoothedBaseReachCoefficient_pos d
  refine ⟨F,htame.mono hsmall hradius,hreach.mono hradius,⟨E.mono ?_ ?_⟩,?_⟩
  · unfold cutWidth
    have h := mul_le_mul_of_nonneg_left hthird hcoef.le
    linarith
  · linarith
  · intro b hb hba
    obtain ⟨hs,hC,hS⟩ := hconfig b hb (hba.trans p.cappedReplacement_budget)
    exact ⟨hs.trans p.cappedRecipe_configuration_stronger,hC,hS⟩

end ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe

namespace ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe
open ExtendibilityPaper.SectionNine.ReverseEquatorialCut
variable {d : ℕ} {a R r A S : ℝ}

/-- The scale reduction of an actual recipe together with the cut of the
same disk. The width and clearance of the cut are proportional to the
thickness of the original recipe. -/
theorem exists_smooth_scale_reduction_equatorialCut [NeZero d]
    (p : StandardNearIdentityRecipe (Ambient d) (Ambient (d+1)) a R)
    (hA : 0<A) (hS : 0<S) (hr : 0<r)
    (hlarge : rawRecipeSmoothThreshold d A S*r≤a) :
    ∃ F : SmoothDiskEmbedding (d+1),
      F.IsTameBoundary (S*(A*r)) ∧ HasReach (F.equator (Fin.last d)) (S*(A*r)) ∧
      Nonempty (EquatorialCut F (cutWidth d (a/3)) (a/48)) ∧
      Configuration.Stronger (F.configuration (Fin.last d) (A*r)) p.configuration ∧
      Nonempty (RoundBall.Source (d+1) ≃ₜ (F.configuration (Fin.last d) (A*r)).C) ∧
      Nonempty (ball (0:Ambient (d+1)) 1 ≃ₜ (F.configuration (Fin.last d) (A*r)).support) := by
  have hc := rawRecipeReplacementConstant_pos d
  have hscale : max 1 S*(A*r)≤rawRecipeReplacementConstant d*a := by
    have hh := mul_le_mul_of_nonneg_left hlarge hc.le
    dsimp [rawRecipeSmoothThreshold] at hh
    have he : rawRecipeReplacementConstant d*((max 1 S*A/rawRecipeReplacementConstant d)*r)=
        max 1 S*(A*r) := by field_simp
    rw [he] at hh
    exact hh
  have hb : 0<A*r := mul_pos hA hr
  have hba : A*r≤rawRecipeReplacementConstant d*a := by
    have hh : A*r≤max 1 S*(A*r) := by
      simpa using mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) S) hb.le
    exact hh.trans hscale
  have hSa : S*(A*r)≤2*rawRecipeReplacementConstant d*a := by
    have hh := (mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) S) hb.le).trans hscale
    nlinarith [mul_pos hc p.thickness_pos]
  obtain ⟨F,htame,hreach,hcut,hrecipe⟩ := p.exists_smoothReplacement_all_thicknesses_equatorialCut
  obtain ⟨hstrong,hcore,hsupport⟩ := hrecipe (A*r) hb hba
  refine ⟨F,htame.mono (mul_pos hS hb) hSa,?_,hcut,hstrong,hcore,hsupport⟩
  exact fun x hx => hreach x (thickening_mono hSa _ hx)

end ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe

namespace ExtendibilityPaper.SectionNine.ReverseEquatorialCut
open ExtendibilityPaper.Geometry ExtendibilityPaper.Geometry.MicroRecipe
namespace EquatorialCut
variable {d : ℕ} {F : SmoothDiskEmbedding (d+1)} {width clearance : ℝ}

/-- A cut point at depth at least the thickness lies in the core. -/
theorem mem_core (E : EquatorialCut F width clearance) {a : ℝ} (ha : 0 < a)
    {x : Ambient (d+1)} (hx : x ∈ E.cut) (h : a ≤ infDist x (range F.boundaryMap)) :
    x ∈ (F.configuration (Fin.last d) a).C := by
  have himg := E.cut_subset hx
  have hfr : x ∉ range F.boundaryMap := fun hmem => by
    rw [infDist_zero_of_mem hmem] at h
    linarith
  have hint : x ∈ interior F.image := by
    by_contra hni
    exact hfr (by rw [F.boundaryMap_range_eq_frontier]; exact ⟨subset_closure himg, hni⟩)
  have hl : x ∉ thickening a (F.lowerPatch (Fin.last d)) := fun hmem => by
    have h1 := (mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty _)).mp hmem
    have h2 : infDist x (range F.boundaryMap) ≤ infDist x (F.lowerPatch (Fin.last d)) :=
      infDist_le_infDist_of_subset
        (image_subset_range _ _ : F.lowerPatch (Fin.last d) ⊆ range F.boundaryMap)
        (F.lowerPatch_nonempty _)
    linarith
  have hu : x ∉ thickening a (F.upperPatch (Fin.last d)) := fun hmem => by
    have h1 := (mem_thickening_iff_infDist_lt (F.upperPatch_nonempty _)).mp hmem
    have h2 : infDist x (range F.boundaryMap) ≤ infDist x (F.upperPatch (Fin.last d)) :=
      infDist_le_infDist_of_subset
        (image_subset_range _ _ : F.upperPatch (Fin.last d) ⊆ range F.boundaryMap)
        (F.upperPatch_nonempty _)
    linarith
  change x ∈ interior F.image \ (thickening a (F.lowerPatch (Fin.last d)) ∪
    thickening a (F.upperPatch (Fin.last d)))
  exact ⟨hint, fun hor => hor.elim hl hu⟩

/-- A cut point closer to the boundary than the thickness lies in the
erased region, is equidistant from the two patches, and has its nearest
boundary point on the equator. -/
theorem mem_erased (E : EquatorialCut F width clearance) {a : ℝ} (haw : a ≤ width)
    {x : Ambient (d+1)} (hx : x ∈ E.cut) (h : infDist x (range F.boundaryMap) < a) :
    x ∈ (F.configuration (Fin.last d) a).E ∧ patchDifference F (Fin.last d) x = 0 ∧
      ∃ γ ∈ F.equator (Fin.last d), dist x γ = infDist x (range F.boundaryMap) := by
  obtain ⟨hl, hu, _⟩ := E.patch_infDist_eq hx (h.trans_le haw)
  refine ⟨?_, ?_, E.ribbon x hx (h.trans_le haw)⟩
  · change x ∈ thickening a (F.lowerPatch (Fin.last d)) ∩ thickening a (F.upperPatch (Fin.last d))
    exact ⟨(mem_thickening_iff_infDist_lt (F.lowerPatch_nonempty _)).mpr (by rw [hl]; exact h),
      (mem_thickening_iff_infDist_lt (F.upperPatch_nonempty _)).mpr (by rw [hu]; exact h)⟩
  · unfold patchDifference
    rw [hl, hu, sub_self]

end EquatorialCut
end ExtendibilityPaper.SectionNine.ReverseEquatorialCut

namespace ExtendibilityPaper.SectionNine
open Geometry Geometry.MicroRecipe ReverseEquatorialCut

/-- The separated configuration of Theorem 9.13 together with the cross
section of its tube. One smooth disk carries the stronger configuration,
with the surviving B and D a quarter thickness apart, and an embedded
closed disk through the middle of the body. Its boundary is the marked
equator. It divides the body into two closed topological balls that meet
the boundary sphere in the two marked patches. At depth at least the
thickness it lies in C, closer to the boundary it lies in the erased
region with its nearest boundary point on the equator, and it never meets
the surviving B or D. Its distance from the upper and lower faces is at
least four times the thickness. -/
theorem exists_separated_scale_reduction_equatorialCut {n : ℕ} [NeZero n] {m r b R : ℝ}
    (hm : 0 < m) (hr : 0 < r)
    (p : StandardNearIdentityRecipe (Ambient n) (Ambient (n+1)) b R)
    (hlarge : rawRecipeSmoothThreshold n (2*m) 4*r ≤ b) :
    let a := m*r
    let j := Fin.last n
    ∃ (F : SmoothDiskEmbedding (n+1)) (E : EquatorialCut F a (b/48)),
      F.IsTameBoundary (8*a) ∧ HasReach (F.equator j) (8*a) ∧ 4*a ≤ b/48 ∧
      ∃ q : Configuration (Ambient (n+1)), Configuration.Stronger q p.configuration ∧
        q.C = (F.configuration j a).C ∧ q.support = (F.configuration j a).support ∧
        (∀ x ∈ q.B, ∀ y ∈ q.D, a/4 < dist x y) ∧
        (∀ x ∈ E.cut, a ≤ infDist x (range F.boundaryMap) → x ∈ q.C) ∧
        (∀ x ∈ E.cut, infDist x (range F.boundaryMap) < a → x ∈ q.E ∧
          ∃ γ ∈ F.equator j, dist x γ = infDist x (range F.boundaryMap)) ∧
        Disjoint E.cut q.B ∧ Disjoint E.cut q.D := by
  dsimp only
  have ha := mul_pos hm hr
  have hbpos := p.thickness_pos
  obtain ⟨F,hT,hreach,⟨E₀⟩,hstrong,_,_⟩ := p.exists_smooth_scale_reduction_equatorialCut
    (by linarith : 0 < 2*m) (by norm_num : (0:ℝ)<4) hr hlarge
  have he : 4*(2*m*r)=8*(m*r) := by ring
  rw [he] at hT hreach
  rw [show 2*m*r=2*(m*r) by ring] at hstrong
  -- the quantitative comparison of the thickness with the recipe thickness
  have hc := smoothedReplacementConstant_pos n
  have hscale : 24*(m*r) ≤ smoothedReplacementConstant n*b := by
    have hh := mul_le_mul_of_nonneg_left hlarge (rawRecipeReplacementConstant_pos n).le
    dsimp [rawRecipeSmoothThreshold, rawRecipeReplacementConstant] at hh ⊢
    rw [max_eq_right (by norm_num : (1:ℝ) ≤ 4)] at hh
    have he' : smoothedReplacementConstant n/3*(4*(2*m)/(smoothedReplacementConstant n/3)*r) =
        8*(m*r) := by field_simp; ring
    rw [he'] at hh
    linarith
  have hC := (mollifierSecondDerivativeConstant n).coe_nonneg
  have hc_le : smoothedReplacementConstant n ≤
      (1/(36*(mollifierSecondDerivativeConstant n:ℝ)+32))/64 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hwide : m*r ≤ cutWidth n (b/3) := by
    unfold cutWidth smoothedBaseReachCoefficient
    have h1 : smoothedReplacementConstant n*b ≤
        (1/(36*(mollifierSecondDerivativeConstant n:ℝ)+32))/64*b :=
      mul_le_mul_of_nonneg_right hc_le hbpos.le
    have h2 : (1/(36*(mollifierSecondDerivativeConstant n:ℝ)+32))/64*b ≤
        24*(1/(8*((mollifierSecondDerivativeConstant n:ℝ)+1))*(b/3)/128) := by
      have h3 : 1/(36*(mollifierSecondDerivativeConstant n:ℝ)+32) ≤
          1/(8*((mollifierSecondDerivativeConstant n:ℝ)+1)) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have h4 := mul_le_mul_of_nonneg_right h3 hbpos.le
      linarith
    linarith
  have hfour : 4*(m*r) ≤ b/48 := by
    have h8 := mul_le_mul_of_nonneg_right (smoothedReplacementConstant_le_eighth n) hbpos.le
    linarith
  let E := E₀.mono hwide le_rfl
  let j := Fin.last n
  let Z := balancedBand F j (m*r) (m*r/4)
  have houter : Z ⊆ balancedBand F j (m*r) (m*r/2) := by
    intro x h
    exact ⟨h.1,le_trans h.2 (by linarith : m*r/4 ≤ m*r/2)⟩
  have hsides : balancedBand F j (m*r) (m*r/2) ⊆
      (F.configuration j (m*r)).B ∪ (F.configuration j (m*r)).D ∪ (F.configuration j (m*r)).E := by
    intro x h
    have hh := h.1
    change x ∈ (_ \ _) ∪ (_ \ _) ∪ (_ ∩ _)
    simp only [mem_union,mem_sdiff,mem_inter_iff] at *
    tauto
  have hsub := houter.trans hsides
  let q := enlargeErased (F.configuration j (m*r)) Z hsub
  obtain ⟨horder,hsep⟩ := separated_equator F j ha Z (Subset.refl _) houter
  have hcoreC : ∀ x ∈ E.cut, m*r ≤ infDist x (range F.boundaryMap) → x ∈ q.C :=
    fun x hx h => E.mem_core ha hx h
  have herased : ∀ x ∈ E.cut, infDist x (range F.boundaryMap) < m*r → x ∈ q.E ∧
      ∃ γ ∈ F.equator j, dist x γ = infDist x (range F.boundaryMap) := by
    intro x hx h
    obtain ⟨h1, _, h3⟩ := E.mem_erased le_rfl hx h
    exact ⟨Or.inl h1, h3⟩
  refine ⟨F,E,hT,hreach,hfour,q,horder.trans hstrong,rfl,?_,hsep,hcoreC,herased,?_,?_⟩
  · ext x
    change x ∈ ((_ \ _) ∪ _ ∪ (_ \ _) ∪ (_ ∪ Z)) ↔ x ∈ _
    have hz := @hsub x
    simp only [Configuration.support,mem_sdiff,mem_union] at *
    tauto
  · apply disjoint_left.mpr
    intro x hx hB
    by_cases h : m*r ≤ infDist x (range F.boundaryMap)
    · exact disjoint_left.mp q.disjoint_BC hB (hcoreC x hx h)
    · exact disjoint_left.mp q.disjoint_BE hB (herased x hx (not_le.mp h)).1
  · apply disjoint_left.mpr
    intro x hx hD
    by_cases h : m*r ≤ infDist x (range F.boundaryMap)
    · exact disjoint_left.mp q.disjoint_CD (hcoreC x hx h) hD
    · exact disjoint_left.mp q.disjoint_DE hD (herased x hx (not_le.mp h)).1

end ExtendibilityPaper.SectionNine

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smoothReplacement_equatorialCut,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smoothReplacement_all_thicknesses_equatorialCut,
      ``ExtendibilityPaper.Geometry.MicroRecipe.StandardNearIdentityRecipe.exists_smooth_scale_reduction_equatorialCut,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.EquatorialCut.mem_core,
      ``ExtendibilityPaper.SectionNine.ReverseEquatorialCut.EquatorialCut.mem_erased,
      ``ExtendibilityPaper.SectionNine.exists_separated_scale_reduction_equatorialCut] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
