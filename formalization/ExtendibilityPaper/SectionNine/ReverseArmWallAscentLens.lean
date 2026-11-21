import ExtendibilityPaper.SectionNine.ReverseArmWallAscentCriterion

/-! # Common ascent of the height wall and the slab on the side of the lens

On the vertical side of the replacement lens, away from the two rounded
edges by `2*η`, the boundary sphere is a product with the vertical line. It
contains the vertical segment of half-length `η/2` through each of its
points. The unit normal of the replacement disk there is therefore
horizontal. Consequently the slab definer has zero vertical derivative at
every point of the tube whose foot lies in this side band, and its
derivative along the foot normal is the full profile rate. The height above
the equator graph has vertical derivative one and horizontal derivative of
norm at most one. One third of twice the vertical unit plus or minus the
foot normal is then a direction of norm at most one along which the height
changes at rate at least `1/3` in the chosen sense and the slab definer
changes at one third of its profile rate with the chosen sign. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Set Function Metric Topology
open scoped ContDiff InnerProductSpace NNReal
namespace ExtendibilityPaper.SectionNine.ReverseArmWallAscent
open ExtendibilityPaper.Geometry RoundBall SmoothedRoundedLens ReverseCompletedArm
  ReverseUniformCompletedArm ReverseArmPhysicalDefiners

section Abstract
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The scale-free ascent direction. `A` is the derivative of the height,
`e` the vertical unit and `ν` a horizontal unit normal. The sign `τ` selects
whether the height should increase or decrease and `σ` the side of the
slab. -/
theorem common_ascent (A : E →L[ℝ] ℝ) (ν e : E) (hν : ‖ν‖ = 1) (he : ‖e‖ = 1)
    (horth : ⟪ν,e⟫_ℝ = 0) (hAe : A e = 1) (hAν : |A ν| ≤ 1) (τ σ : ℝ)
    (hτ : τ = 1 ∨ τ = -1) (hσ : σ = 1 ∨ σ = -1) :
    ‖(1/3:ℝ) • ((2*τ) • e + σ • ν)‖ ≤ 1 ∧
      1/3 ≤ τ * A ((1/3:ℝ) • ((2*τ) • e + σ • ν)) ∧
      ⟪ν,(1/3:ℝ) • ((2*τ) • e + σ • ν)⟫_ℝ = σ/3 := by
  have hτa : |τ| = 1 := by rcases hτ with rfl | rfl <;> simp
  have hσa : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨hl,hu⟩ := abs_le.mp hAν
  refine ⟨?_,?_,?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1/3)]
    have h := norm_add_le ((2*τ) • e) (σ • ν)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, hτa, hσa, he, hν,
      abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
    linarith
  · rw [map_smul, map_add, map_smul, map_smul, hAe]
    simp only [smul_eq_mul]
    rcases hτ with rfl | rfl <;> rcases hσ with rfl | rfl <;> linarith
  · rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, horth,
      real_inner_self_eq_norm_sq, hν]
    ring

end Abstract

section Height
variable {d : ℕ} (ρ : ℝ) (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))

/-- The vertical unit vector of the lens in Euclidean coordinates. -/
def verticalUnit (d : ℕ) : Ambient (d+1) :=
  ambientEquiv d (WithLp.toLp 2 ((0:Ambient d),(1:ℝ)))

/-- The height above the equator graph in Euclidean coordinates. -/
def euclideanHeight (x : Ambient (d+1)) : ℝ := wall ρ f g hf hg ((ambientEquiv d).symm x)

theorem norm_verticalUnit (d : ℕ) : ‖verticalUnit d‖ = 1 := by
  rw [verticalUnit, LinearIsometryEquiv.norm_map]
  have h := WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 ((0:Ambient d),(1:ℝ)))
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, norm_zero, norm_one] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [h]; norm_num)

theorem inner_verticalUnit (h : Ambient (d+1)) :
    ⟪h,verticalUnit d⟫_ℝ = ((ambientEquiv d).symm h).snd := by
  have e : h = ambientEquiv d ((ambientEquiv d).symm h) :=
    ((ambientEquiv d).apply_symm_apply h).symm
  conv_lhs => rw [e]
  rw [verticalUnit, LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply]
  simp

variable {ρ} (hρ : 0 < ρ)

include hρ in
theorem euclideanHeight_fderiv_apply (x u : Ambient (d+1)) :
    fderiv ℝ (euclideanHeight ρ f g hf hg) x u = ((ambientEquiv d).symm u).snd -
      (1/2)*(fderiv ℝ (smoothedSheetHeight d ρ f hf) ((ambientEquiv d).symm x).fst
          ((ambientEquiv d).symm u).fst +
        fderiv ℝ (smoothedSheetHeight d ρ g hg) ((ambientEquiv d).symm x).fst
          ((ambientEquiv d).symm u).fst) := by
  have h := (wall_hasFDerivAt hρ f g hf hg ((ambientEquiv d).symm x)).comp x
    ((ambientEquiv d).symm.toContinuousLinearEquiv.hasFDerivAt)
  have e : fderiv ℝ (euclideanHeight ρ f g hf hg) x = _ := h.fderiv
  rw [e]
  simp [sndL, fstL]
  ring

include hρ in
/-- The height has vertical derivative one. -/
theorem euclideanHeight_vertical (x : Ambient (d+1)) :
    fderiv ℝ (euclideanHeight ρ f g hf hg) x (verticalUnit d) = 1 := by
  rw [euclideanHeight_fderiv_apply f g hf hg hρ, verticalUnit,
    LinearIsometryEquiv.symm_apply_apply]
  simp

include hρ in
/-- Along horizontal directions the height changes at rate at most one. -/
theorem euclideanHeight_horizontal (x h : Ambient (d+1)) (horth : ⟪h,verticalUnit d⟫_ℝ = 0) :
    |fderiv ℝ (euclideanHeight ρ f g hf hg) x h| ≤ ‖h‖ := by
  rw [inner_verticalUnit] at horth
  rw [euclideanHeight_fderiv_apply f g hf hg hρ, horth, zero_sub, abs_neg]
  set v := ((ambientEquiv d).symm h).fst with hv
  have hvn : ‖v‖ ≤ ‖h‖ := by
    have h1 := norm_fst_le ((ambientEquiv d).symm h)
    rwa [LinearIsometryEquiv.norm_map] at h1
  have hl : ‖fderiv ℝ (smoothedSheetHeight d ρ f hf) ((ambientEquiv d).symm x).fst‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (smoothedSheetHeight_spec d hρ f hf).2.1
      (x₀ := ((ambientEquiv d).symm x).fst)
  have hu : ‖fderiv ℝ (smoothedSheetHeight d ρ g hg) ((ambientEquiv d).symm x).fst‖ ≤ 1 := by
    simpa using norm_fderiv_le_of_lipschitz ℝ (smoothedSheetHeight_spec d hρ g hg).2.1
      (x₀ := ((ambientEquiv d).symm x).fst)
  have a1 := (fderiv ℝ (smoothedSheetHeight d ρ f hf) ((ambientEquiv d).symm x).fst).le_opNorm v
  have a2 := (fderiv ℝ (smoothedSheetHeight d ρ g hg) ((ambientEquiv d).symm x).fst).le_opNorm v
  rw [Real.norm_eq_abs] at a1 a2
  have b1 := a1.trans (mul_le_of_le_one_left (norm_nonneg v) hl)
  have b2 := a2.trans (mul_le_of_le_one_left (norm_nonneg v) hu)
  have habs := abs_add_le (fderiv ℝ (smoothedSheetHeight d ρ f hf) ((ambientEquiv d).symm x).fst v)
    (fderiv ℝ (smoothedSheetHeight d ρ g hg) ((ambientEquiv d).symm x).fst v)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith

end Height

section Lens
variable (d : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
variable (f g : Ambient d → Ambient d × ℝ)
variable (hf : LipschitzOnWith (1/2) (fun x => f x-(x,0)) (closedBall (0:Ambient d) 1))
variable (hg : LipschitzOnWith (1/2) (fun x => g x-(x,0)) (closedBall (0:Ambient d) 1))
variable (η b : ℝ)
variable (hfg : EqOn f g (sphere (0:Ambient d) 1))
variable (horder : ∀ z ∈ diskSheetBaseHomeomorph f hf '' ball (0:Ambient d) 1,
  diskSheetGraphHeight f hf z < diskSheetGraphHeight g hg z)
variable (hη : 0 < η) (hηsmall : η ≤ 1/8) (hb : 4*η ≤ b)

local notation "W" => WithLp 2 (Ambient d × ℝ)
local notation "F₀" => diskEmbedding d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
local notation "lo" => smoothedSheetHeight d ρ f hf
local notation "up" => smoothedSheetHeight d ρ g hg
local notation "ψ" => smoothedLensSide d ρ hρ f hf

/-- The side band of the lens: the vertical wall, at vertical distance at
least `2*η` inside the two edges where the rounding takes place. -/
def sideBand : Set W :=
  {p | ψ p.fst = 0 ∧ lo p.fst - b - p.snd ≤ -(2*η) ∧ p.snd - up p.fst - b ≤ -(2*η)}

include hη in
theorem lens_level_of_side {q : W} (hψ : ψ q.fst = 0) (h1 : lo q.fst - b - q.snd ≤ -(3/2*η))
    (h2 : q.snd - up q.fst - b ≤ -(3/2*η)) :
    smoothedRoundedLensFunction d ρ hρ f g hf hg η b q = 0 := by
  change smoothMaximum η (ψ q.fst)
    (smoothMaximum η (lo q.fst - b - q.snd) (q.snd - up q.fst - b)) = 0
  have hin := smoothMaximum_le_max_add hη (lo q.fst - b - q.snd) (q.snd - up q.fst - b)
  have hm : max (lo q.fst - b - q.snd) (q.snd - up q.fst - b) ≤ -(3/2*η) := max_le h1 h2
  rw [hψ, smoothMaximum_eq_left hη (by linarith)]

/-- The boundary sphere contains the vertical segment of half-length `η/2`
through every point of the side band. -/
theorem diskEmbedding_side_segment (x : Boundary (d+1)) (p : W)
    (hp : (F₀).boundaryMap x = ambientEquiv d p)
    (hband : p ∈ sideBand d ρ hρ f g hf hg η b) :
    ∀ s : ℝ, |s| < η/2 → (F₀).boundaryMap x + s • verticalUnit d ∈ range (F₀).boundaryMap := by
  intro s hs
  obtain ⟨hψ,h1,h2⟩ := hband
  obtain ⟨hl,hu⟩ := abs_lt.mp hs
  rw [diskEmbedding_boundary_range, hp, verticalUnit, ← map_smul, ← map_add]
  change euclideanFunction d ρ hρ f g hf hg η b
    (ambientEquiv d (p + s • WithLp.toLp 2 ((0:Ambient d),(1:ℝ)))) = 0
  rw [euclideanFunction_ambientEquiv]
  have hfst : (p + s • WithLp.toLp 2 ((0:Ambient d),(1:ℝ))).fst = p.fst := by simp
  have hsnd : (p + s • WithLp.toLp 2 ((0:Ambient d),(1:ℝ))).snd = p.snd + s := by simp
  apply lens_level_of_side d ρ hρ f g hf hg η b hη
  · rw [hfst]
    exact hψ
  · rw [hfst, hsnd]
    linarith
  · rw [hfst, hsnd]
    linarith

/-- The unit normal of the replacement disk is horizontal on the side band. -/
theorem diskEmbedding_normal_horizontal (normal : (F₀).toImmersedRegion.UnitNormal) {R : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube (F₀).toImmersedRegion normal) (univ ×ˢ Ioo (-R) R))
    (hR : 0 < R) (x : Boundary (d+1)) (p : W)
    (hp : (F₀).boundaryMap x = ambientEquiv d p)
    (hband : p ∈ sideBand d ρ hρ f g hf hg η b) :
    ⟪normal.map x,verticalUnit d⟫_ℝ = 0 :=
  normal_orthogonal_of_segment (F₀) normal hTube hR x (verticalUnit d) (half_pos hη)
    (diskEmbedding_side_segment d ρ hρ f g hf hg η b hfg horder hη hηsmall hb x p hp hband)

/-- The common ascent direction of the height and the slab definer at a
point of the tube whose foot lies in the side band. The signs select the
sense of the height and the side of the slab. -/
theorem lens_wall_slab_ascent (normal : (F₀).toImmersedRegion.UnitNormal) {R : ℝ}
    (hTube : InjOn (WorkingCollar.normalTube (F₀).toImmersedRegion normal) (univ ×ˢ Ioo (-R) R))
    (hc : (F₀).toImmersedRegion.CurvatureBound normal R)
    {θ : ℝ → ℝ} {T₀ c : ℝ} {C₁ C₂ : ℝ≥0} (P : SlabProfile θ T₀ c C₁ C₂)
    (hR : 0 < R) {z : Ambient (d+1)}
    (hz : z ∈ thickening R (range (F₀).boundaryMap)) (p : W)
    (hp : (F₀).boundaryMap ((F₀).toImmersedRegion.normalTubeCoordinates normal hTube
      ⟨z,hz⟩).val.1 = ambientEquiv d p)
    (hband : p ∈ sideBand d ρ hρ f g hf hg η b) (τ σ : ℝ)
    (hτ : τ = 1 ∨ τ = -1) (hσ : σ = 1 ∨ σ = -1) :
    ∃ u : Ambient (d+1), ‖u‖ ≤ 1 ∧
      1/3 ≤ τ * fderiv ℝ (euclideanHeight ρ f g hf hg) z u ∧
      fderiv ℝ (slabDefiner (F₀) θ) z u =
        deriv θ ((F₀).signedNormalHeight normal hTube z) * (σ/3) := by
  set x := ((F₀).toImmersedRegion.normalTubeCoordinates normal hTube ⟨z,hz⟩).val.1 with hx
  have horth := diskEmbedding_normal_horizontal d ρ hρ f g hf hg η b hfg horder hη hηsmall hb
    normal hTube hR x p hp hband
  obtain ⟨h1,h2,h3⟩ := common_ascent (fderiv ℝ (euclideanHeight ρ f g hf hg) z)
    (normal.map x) (verticalUnit d) (normal.norm_one x) (norm_verticalUnit d) horth
    (euclideanHeight_vertical f g hf hg hρ z)
    ((euclideanHeight_horizontal f g hf hg hρ z (normal.map x) horth).trans
      (le_of_eq (normal.norm_one x))) τ σ hτ hσ
  refine ⟨_,h1,h2,?_⟩
  rw [fderiv_slabDefiner_apply (F₀) normal hTube hc P hz, h3]

end Lens

end ExtendibilityPaper.SectionNine.ReverseArmWallAscent

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.SectionNine.ReverseArmWallAscent.common_ascent,
      ``ExtendibilityPaper.SectionNine.ReverseArmWallAscent.diskEmbedding_side_segment,
      ``ExtendibilityPaper.SectionNine.ReverseArmWallAscent.diskEmbedding_normal_horizontal,
      ``ExtendibilityPaper.SectionNine.ReverseArmWallAscent.lens_wall_slab_ascent] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
#print axioms ExtendibilityPaper.SectionNine.ReverseArmWallAscent.lens_wall_slab_ascent
