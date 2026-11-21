import ExtendibilityPaper.SectionNine.HairpinCoordinates
import ExtendibilityPaper.SectionNine.UniformEntropy

/-! Scale covariance of the microscopic hypothesis. A positive Euclidean
similarity `x ↦ c • e x + v` moves the positions of an ambient spin system.
Site labels, local Hilbert spaces and the global state are literally the
same. Every scheduled microscopic recipe at thickness `a` and radius `R` is
carried to an actual scheduled recipe at thickness `c*a` and radius `c*R`,
with all four regions the images of the original ones, in every ambient
dimension including the point recipes of dimension one. The transformed
recipe is constructed; its membership in the scheduled family is proved.
The change of Euclidean frame `Hairpin.microExtendible_reframe` is the case
of ratio one and no translation. -/
noncomputable section
namespace ExtendibilityPaper.SectionNine.HairpinPhysicalScale
open Geometry Geometry.MicroRecipe Set Metric
universe u v

/-- A positive Euclidean similarity `x ↦ ratio • frame x + shift`. -/
structure Similarity (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  ratio : ℝ
  ratio_pos : 0 < ratio
  frame : V ≃ₗᵢ[ℝ] V
  shift : V

namespace Similarity
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (T : Similarity V)

/-- The point map of the similarity. -/
def map (x : V) : V := T.ratio • T.frame x + T.shift

instance : CoeFun (Similarity V) (fun _ => V → V) := ⟨map⟩

theorem apply_eq (x : V) : T x = T.ratio • T.frame x + T.shift := rfl

/-- The inverse similarity, with ratio `ratio⁻¹`. -/
def symm : Similarity V where
  ratio := T.ratio⁻¹
  ratio_pos := inv_pos.mpr T.ratio_pos
  frame := T.frame.symm
  shift := -(T.ratio⁻¹ • T.frame.symm T.shift)

@[simp] theorem symm_ratio : T.symm.ratio = T.ratio⁻¹ := rfl

@[simp] theorem symm_apply_apply (x : V) : T.symm (T x) = x := by
  simp only [apply_eq, symm, map_add, map_smul, LinearIsometryEquiv.symm_apply_apply, smul_add,
    smul_smul, inv_mul_cancel₀ T.ratio_pos.ne', one_smul]
  abel

@[simp] theorem apply_symm_apply (x : V) : T (T.symm x) = x := by
  simp only [apply_eq, symm, map_add, map_smul, map_neg, LinearIsometryEquiv.apply_symm_apply,
    smul_add, smul_neg, smul_smul, mul_inv_cancel₀ T.ratio_pos.ne', one_smul]
  abel

theorem injective : Function.Injective T := Function.LeftInverse.injective T.symm_apply_apply

theorem surjective : Function.Surjective T := Function.RightInverse.surjective T.apply_symm_apply

/-- Distances are multiplied by exactly the ratio. -/
theorem dist_apply (x y : V) : dist (T x) (T y) = T.ratio * dist x y := by
  simp only [apply_eq, dist_add_right, dist_smul₀, Real.norm_of_nonneg T.ratio_pos.le,
    T.frame.dist_map]

theorem continuous : Continuous T :=
  (continuous_const.smul T.frame.continuous).add continuous_const

/-- The similarity as a homeomorphism of the ambient space. -/
def toHomeomorph : V ≃ₜ V where
  toFun := T
  invFun := T.symm
  left_inv := T.symm_apply_apply
  right_inv := T.apply_symm_apply
  continuous_toFun := T.continuous
  continuous_invFun := T.symm.continuous

@[simp] theorem toHomeomorph_apply (x : V) : T.toHomeomorph x = T x := rfl

theorem mem_ball_apply {x y : V} {r : ℝ} : T y ∈ ball (T x) (T.ratio * r) ↔ y ∈ ball x r := by
  rw [mem_ball, mem_ball, T.dist_apply, mul_lt_mul_iff_right₀ T.ratio_pos]

/-- Balls go to balls of the scaled radius. -/
theorem image_ball (x : V) (r : ℝ) : T '' ball x r = ball (T x) (T.ratio * r) := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact T.mem_ball_apply.mpr hz
  · intro hy
    refine ⟨T.symm y, ?_, T.apply_symm_apply y⟩
    rw [← T.apply_symm_apply y] at hy
    exact T.mem_ball_apply.mp hy

/-- Metric neighborhoods go to metric neighborhoods of the scaled width. -/
theorem image_thickening (a : ℝ) (S : Set V) :
    T '' thickening a S = thickening (T.ratio * a) (T '' S) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, h⟩ := mem_thickening_iff.mp hx
    refine mem_thickening_iff.mpr ⟨T z, ⟨z, hz, rfl⟩, ?_⟩
    rw [T.dist_apply]
    exact mul_lt_mul_of_pos_left h T.ratio_pos
  · intro hy
    obtain ⟨_, ⟨z, hz, rfl⟩, h⟩ := mem_thickening_iff.mp hy
    refine ⟨T.symm y, mem_thickening_iff.mpr ⟨z, hz, ?_⟩, T.apply_symm_apply y⟩
    rw [← T.apply_symm_apply y, T.dist_apply] at h
    exact lt_of_mul_lt_mul_left h T.ratio_pos.le

/-- A linear isometry as the similarity of ratio one without translation. -/
def ofIsometry (e : V ≃ₗᵢ[ℝ] V) : Similarity V := ⟨1, one_pos, e, 0⟩

@[simp] theorem ofIsometry_ratio (e : V ≃ₗᵢ[ℝ] V) : (ofIsometry e).ratio = 1 := rfl

@[simp] theorem ofIsometry_apply (e : V ≃ₗᵢ[ℝ] V) (x : V) : ofIsometry e x = e x := by
  simp [apply_eq, ofIsometry]

/-- The dilation `x ↦ c • x` about the origin. -/
def dilation (c : ℝ) (hc : 0 < c) : Similarity V := ⟨c, hc, LinearIsometryEquiv.refl ℝ V, 0⟩

@[simp] theorem dilation_ratio (c : ℝ) (hc : 0 < c) : (dilation (V := V) c hc).ratio = c := rfl

@[simp] theorem dilation_apply (c : ℝ) (hc : 0 < c) (x : V) : dilation c hc x = c • x := by
  simp [apply_eq, dilation]

/-- The dilation composed with the point reflection, `x ↦ -(c • x)`. -/
def reflectedDilation (c : ℝ) (hc : 0 < c) : Similarity V := ⟨c, hc, LinearIsometryEquiv.neg ℝ, 0⟩

@[simp] theorem reflectedDilation_ratio (c : ℝ) (hc : 0 < c) :
    (reflectedDilation (V := V) c hc).ratio = c := rfl

@[simp] theorem reflectedDilation_apply (c : ℝ) (hc : 0 < c) (x : V) :
    reflectedDilation c hc x = -(c • x) := by
  simp [apply_eq, reflectedDilation]

end Similarity

section System
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The same spins at the positions moved by the similarity. The site
labels, local dimensions and hence the site bases are unchanged. -/
def similarSystem (H : AmbientSpinSystem.{u,v} V) (T : Similarity V) : AmbientSpinSystem.{u,v} V where
  Site := H.Site
  dim := H.dim
  dim_pos := H.dim_pos
  position i := T (H.position i)
  finite_on_compact K h :=
    H.finite_on_compact (T ⁻¹' K) (T.toHomeomorph.isCompact_preimage.mpr h)

@[simp] theorem similarSystem_position (H : AmbientSpinSystem.{u,v} V) (T : Similarity V) (i : H.Site) :
    (similarSystem H T).position i = T (H.position i) := rfl

/-- Two systems with the same labels and dimensions are equal as soon as
their position maps are. -/
theorem system_ext {E : Type u} [TopologicalSpace E] {Site : Type v} {dim : Site → ℕ}
    {dp : ∀ i, 0 < dim i} {p q : Site → E} (h : p = q)
    (hp : ∀ K : Set E, IsCompact K → {i | p i ∈ K}.Finite)
    (hq : ∀ K : Set E, IsCompact K → {i | q i ∈ K}.Finite) :
    (⟨Site, p, dim, dp, hp⟩ : AmbientSpinSystem.{u,v} E) = ⟨Site, q, dim, dp, hq⟩ := by
  subst h
  rfl

/-- Moving by a similarity and then by its inverse restores the system. -/
theorem similarSystem_symm_cancel (H : AmbientSpinSystem.{u,v} V) (T : Similarity V) :
    similarSystem (similarSystem H T) T.symm = H :=
  system_ext (funext fun i => T.symm_apply_apply (H.position i)) _ _

theorem similarSystem_cancel_symm (H : AmbientSpinSystem.{u,v} V) (T : Similarity V) :
    similarSystem (similarSystem H T.symm) T = H :=
  system_ext (funext fun i => T.apply_symm_apply (H.position i)) _ _

end System

section Recipe
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The image of a four-region configuration. -/
def imageConfiguration (T : Similarity V) (q : Configuration V) : Configuration V where
  B := T '' q.B
  C := T '' q.C
  D := T '' q.D
  E := T '' q.E
  disjoint_BC := (disjoint_image_iff T.injective).mpr q.disjoint_BC
  disjoint_BD := (disjoint_image_iff T.injective).mpr q.disjoint_BD
  disjoint_BE := (disjoint_image_iff T.injective).mpr q.disjoint_BE
  disjoint_CD := (disjoint_image_iff T.injective).mpr q.disjoint_CD
  disjoint_CE := (disjoint_image_iff T.injective).mpr q.disjoint_CE
  disjoint_DE := (disjoint_image_iff T.injective).mpr q.disjoint_DE

theorem configuration_ext {X : Type*} {p q : Configuration X}
    (hB : p.B = q.B) (hC : p.C = q.C) (hD : p.D = q.D) (hE : p.E = q.E) : p = q := by
  cases p; cases q; cases hB; cases hC; cases hD; cases hE; rfl

theorem imageConfiguration_support (T : Similarity V) (q : Configuration V) :
    (imageConfiguration T q).support = T '' q.support := by
  simp only [Configuration.support, imageConfiguration, image_union]

private theorem image_symm_image (T : Similarity V) (S : Set V) : T.symm '' (T '' S) = S := by
  rw [image_image]
  simp only [Similarity.symm_apply_apply, image_id']

private theorem image_image_symm (T : Similarity V) (S : Set V) : T '' (T.symm '' S) = S := by
  rw [image_image]
  simp only [Similarity.apply_symm_apply, image_id']

@[simp] theorem imageConfiguration_symm_image (T : Similarity V) (q : Configuration V) :
    imageConfiguration T.symm (imageConfiguration T q) = q :=
  configuration_ext (image_symm_image T _) (image_symm_image T _) (image_symm_image T _)
    (image_symm_image T _)

@[simp] theorem imageConfiguration_image_symm (T : Similarity V) (q : Configuration V) :
    imageConfiguration T (imageConfiguration T.symm q) = q :=
  configuration_ext (image_image_symm T _) (image_image_symm T _) (image_image_symm T _)
    (image_image_symm T _)

omit [NormedSpace ℝ E] in
/-- The graph-lens partition of the composed map at the scaled thickness is
the image of the original partition. -/
theorem configurationOfMap_similar (T : Similarity V) (g : GraphLens E) (Φ : E × ℝ → V) (a : ℝ) :
    g.configurationOfMap (T ∘ Φ) (T.ratio * a) = imageConfiguration T (g.configurationOfMap Φ a) := by
  apply configuration_ext <;>
    simp only [GraphLens.configurationOfMap, imageConfiguration, image_comp, ← T.image_thickening,
      image_sdiff T.injective, image_inter T.injective, image_union]

/-- The normalized sheet deviation at the scaled radius is the frame image
of the original one, up to a constant vector. -/
theorem normalizedSheetDeviation_similar (T : Similarity V) (R : ℝ) (h : E → V)
    (w : E →ₗᵢ[ℝ] V) (z : E) :
    normalizedSheetDeviation (T.ratio * R / 6) (fun x => T (h x)) (T.frame.toLinearIsometry.comp w) z =
      T.frame (normalizedSheetDeviation (R / 6) h w z) + (T.ratio * R / 6)⁻¹ • T.shift := by
  have hc : (T.ratio * R / 6)⁻¹ * T.ratio = (R / 6)⁻¹ := by
    rw [mul_div_assoc, mul_inv, mul_comm, ← mul_assoc, mul_inv_cancel₀ T.ratio_pos.ne', one_mul]
  simp only [normalizedSheetDeviation, Similarity.apply_eq, smul_add, smul_smul, hc, map_sub, map_smul,
    LinearIsometry.coe_comp, Function.comp_apply, LinearIsometryEquiv.coe_toLinearIsometry]
  abel

theorem lipschitzOn_normalizedSheetDeviation_similar (T : Similarity V) (R : ℝ) (h : E → V)
    (w : E →ₗᵢ[ℝ] V) {S : Set E}
    (hl : LipschitzOnWith (1 / 2) (normalizedSheetDeviation (R / 6) h w) S) :
    LipschitzOnWith (1 / 2)
      (normalizedSheetDeviation (T.ratio * R / 6) (fun x => T (h x)) (T.frame.toLinearIsometry.comp w)) S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [normalizedSheetDeviation_similar, normalizedSheetDeviation_similar, dist_add_right,
    T.frame.dist_map]
  exact hl.dist_le_mul x hx y hy

private theorem agrees_similar (T : Similarity V) (base normal : V) (t : ℝ) :
    T (base + t • normal) = T base + t • (T.ratio • T.frame normal) := by
  simp only [Similarity.apply_eq, map_add, map_smul, smul_add, smul_comm T.ratio t]
  abel

/-- The standard recipe moved by the similarity, at the scaled thickness
and radius. The lens and equator are unchanged; the chart is composed. -/
def moveRecipe {a R : ℝ} (q : StandardNearIdentityRecipe E V a R) (T : Similarity V) :
    StandardNearIdentityRecipe E V (T.ratio * a) (T.ratio * R) where
  lens := q.lens
  chart := q.chart.trans T.toHomeomorph
  horizontal := T.frame.toLinearIsometry.comp q.horizontal
  localBase x := T (q.localBase x)
  localNormal x := T.ratio • T.frame (q.localNormal x)
  agrees := by
    intro p hp
    change T (q.chart p) = _
    rw [q.agrees hp]
    exact agrees_similar T _ _ _
  equator := q.equator
  equator_norm := q.equator_norm
  radius_pos := mul_pos T.ratio_pos q.radius_pos
  thickness_pos := mul_pos T.ratio_pos q.thickness_pos
  thickness_le := by
    have h := mul_le_mul_of_nonneg_left q.thickness_le T.ratio_pos.le
    linarith
  lower_nearflat :=
    lipschitzOn_normalizedSheetDeviation_similar T R (fun x => q.chart (x, q.lens.lower x))
      q.horizontal q.lower_nearflat
  upper_nearflat :=
    lipschitzOn_normalizedSheetDeviation_similar T R (fun x => q.chart (x, q.lens.upper x))
      q.horizontal q.upper_nearflat

theorem moveRecipe_configuration {a R : ℝ} (q : StandardNearIdentityRecipe E V a R) (T : Similarity V) :
    (moveRecipe q T).configuration = imageConfiguration T q.configuration :=
  configurationOfMap_similar T q.lens q.chart a

/-- The point recipe moved by the similarity. Its endpoint gap is scaled. -/
def movePointRecipe [Subsingleton E] {a R : ℝ} (q : StandardPointNearIdentityRecipe E V a R)
    (T : Similarity V) : StandardPointNearIdentityRecipe E V (T.ratio * a) (T.ratio * R) where
  lens := q.lens
  chart := q.chart.trans T.toHomeomorph
  localBase x := T (q.localBase x)
  localNormal x := T.ratio • T.frame (q.localNormal x)
  agrees := by
    intro p hp
    change T (q.chart p) = _
    rw [q.agrees hp]
    exact agrees_similar T _ _ _
  thickness_pos := mul_pos T.ratio_pos q.thickness_pos
  gap_enclosed := by
    change dist (T (q.chart (0, q.lens.upper 0))) (T (q.chart (0, q.lens.lower 0))) + T.ratio * a ≤
      T.ratio * R
    rw [T.dist_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left q.gap_enclosed T.ratio_pos.le

theorem movePointRecipe_configuration [Subsingleton E] {a R : ℝ}
    (q : StandardPointNearIdentityRecipe E V a R) (T : Similarity V) :
    (movePointRecipe q T).configuration = imageConfiguration T q.configuration :=
  configurationOfMap_similar T q.lens q.chart a

end Recipe

section Scheduled
variable {d : ℕ}

/-- The image of a scheduled microscopic configuration is a scheduled
configuration at the scaled thickness and radius, in every dimension. -/
theorem imageConfiguration_mem_scheduled (T : Similarity (Ambient d)) {micro r : ℝ}
    {cfg : Configuration (Ambient d)} (h : cfg ∈ standardScheduledConfigurations d micro r) :
    imageConfiguration T cfg ∈ standardScheduledConfigurations d (T.ratio * micro) (T.ratio * r) := by
  by_cases hd : d = 1
  · simp only [standardScheduledConfigurations, ite_eq_left hd] at h ⊢
    obtain ⟨q, rfl⟩ := h
    exact ⟨movePointRecipe q T, movePointRecipe_configuration q T⟩
  · simp only [standardScheduledConfigurations, ite_eq_right hd] at h ⊢
    obtain ⟨q, rfl⟩ := h
    exact ⟨moveRecipe q T, moveRecipe_configuration q T⟩

/-- Exact covariance of the scheduled family: the image is scheduled at the
scaled parameters if and only if the original is scheduled. -/
theorem imageConfiguration_mem_scheduled_iff (T : Similarity (Ambient d)) {micro r : ℝ}
    {cfg : Configuration (Ambient d)} :
    imageConfiguration T cfg ∈ standardScheduledConfigurations d (T.ratio * micro) (T.ratio * r) ↔
      cfg ∈ standardScheduledConfigurations d micro r := by
  refine ⟨fun h => ?_, imageConfiguration_mem_scheduled T⟩
  have h' := imageConfiguration_mem_scheduled T.symm h
  rwa [imageConfiguration_symm_image, Similarity.symm_ratio, inv_mul_cancel_left₀ T.ratio_pos.ne',
    inv_mul_cancel_left₀ T.ratio_pos.ne'] at h'

/-- The scheduled family at the scaled parameters is exactly the family of
images of the scheduled family at the original parameters. -/
theorem scheduled_similar_eq_image (T : Similarity (Ambient d)) (micro r : ℝ) :
    standardScheduledConfigurations d (T.ratio * micro) (T.ratio * r) =
      imageConfiguration T '' standardScheduledConfigurations d micro r := by
  ext cfg
  constructor
  · intro h
    refine ⟨imageConfiguration T.symm cfg, ?_, imageConfiguration_image_symm T cfg⟩
    rw [← imageConfiguration_mem_scheduled_iff T, imageConfiguration_image_symm]
    exact h
  · rintro ⟨q, hq, rfl⟩
    exact imageConfiguration_mem_scheduled T hq

end Scheduled

section Quantum
variable {V : Type u} [NormedAddCommGroup V] [NormedSpace ℝ V] [ProperSpace V]

private theorem finite_config_ext {Ω : Type*} [DecidableEq Ω]
    {p q : FiniteLocalAxioms.Configuration Ω}
    (hB : p.B = q.B) (hC : p.C = q.C) (hD : p.D = q.D) (hE : p.E = q.E) : p = q := by
  cases p; cases q; cases hB; cases hC; cases hD; cases hE; rfl

/-- The complete finite test of the image configuration in the moved system
is the test of the original configuration in the original system: the same
four finite sets of the same site labels. -/
theorem ambientConfiguration_similar (H : AmbientSpinSystem.{u,v} V) (T : Similarity V)
    (cfg : Configuration V) (hb : Bornology.IsBounded cfg.support)
    (hb' : Bornology.IsBounded (imageConfiguration T cfg).support) :
    (imageConfiguration T cfg).ambientConfiguration (similarSystem H T) hb' =
      cfg.ambientConfiguration H hb := by
  have htest (S : Set V) (i : H.Site) : (similarSystem H T).position i ∈ T '' S ↔ H.position i ∈ S :=
    T.injective.mem_set_image
  apply finite_config_ext <;> apply Finset.ext <;> intro i
  · exact ((imageConfiguration T cfg).mem_ambientConfiguration_B (similarSystem H T) hb' i).trans
      ((htest _ i).trans (cfg.mem_ambientConfiguration_B H hb i).symm)
  · exact ((imageConfiguration T cfg).mem_ambientConfiguration_C (similarSystem H T) hb' i).trans
      ((htest _ i).trans (cfg.mem_ambientConfiguration_C H hb i).symm)
  · exact ((imageConfiguration T cfg).mem_ambientConfiguration_D (similarSystem H T) hb' i).trans
      ((htest _ i).trans (cfg.mem_ambientConfiguration_D H hb i).symm)
  · exact ((imageConfiguration T cfg).mem_ambientConfiguration_E (similarSystem H T) hb' i).trans
      ((htest _ i).trans (cfg.mem_ambientConfiguration_E H hb i).symm)

/-- Sites of the moved system in the image of a bounded region. -/
theorem regionSites_similar (H : AmbientSpinSystem.{u,v} V) (T : Similarity V) (U : Set V)
    (hU : Bornology.IsBounded U) (hU' : Bornology.IsBounded (T '' U)) :
    (similarSystem H T).regionSites (T '' U) hU' = H.regionSites U hU := by
  ext i
  exact ((similarSystem H T).mem_regionSites _ _ i).trans
    (Iff.trans T.injective.mem_set_image (H.mem_regionSites _ _ i).symm)

/-- Sites of the moved system in a ball about an image point. -/
theorem regionSites_similar_ball (H : AmbientSpinSystem.{u,v} V) (T : Similarity V) (x : V) (r : ℝ) :
    (similarSystem H T).regionSites (ball (T x) (T.ratio * r)) isBounded_ball =
      H.regionSites (ball x r) isBounded_ball := by
  ext i
  exact ((similarSystem H T).mem_regionSites _ _ i).trans
    (Iff.trans T.mem_ball_apply (H.mem_regionSites _ _ i).symm)

end Quantum

section Micro
variable {d : ℕ}

/-- **Scale covariance of the microscopic hypothesis.** The same global
state is microscopically extendible for the moved system at thickness
`c*micro` and radius `c*r` if and only if it is for the original system at
thickness `micro` and radius `r`. Every dimension is included. -/
theorem microExtendible_similar_iff (H : AmbientSpinSystem.{0,u} (Ambient d))
    (T : Similarity (Ambient d)) (g : GlobalState H.siteBasis) {micro r : ℝ} :
    MicroExtendible (similarSystem H T) g (T.ratio * micro) (T.ratio * r) ↔
      MicroExtendible H g micro r := by
  constructor
  · intro hg cfg hcfg hb
    have hmem := imageConfiguration_mem_scheduled T hcfg
    have hb' : Bornology.IsBounded (imageConfiguration T cfg).support :=
      isBounded_ball.subset (standardScheduledConfigurations_support_bounded hmem).choose_spec.2
    have h := hg (imageConfiguration T cfg) hmem hb'
    rw [ambientConfiguration_similar H T cfg hb hb'] at h
    exact h
  · intro hg cfg' hcfg' hb'
    obtain ⟨cfg, hcfg, rfl⟩ : ∃ cfg ∈ standardScheduledConfigurations d micro r,
        imageConfiguration T cfg = cfg' := by
      rw [scheduled_similar_eq_image] at hcfg'
      exact hcfg'
    have hb : Bornology.IsBounded cfg.support :=
      isBounded_ball.subset (standardScheduledConfigurations_support_bounded hcfg).choose_spec.2
    have h := hg cfg hcfg hb
    rw [← ambientConfiguration_similar H T cfg hb hb'] at h
    exact h

/-- Passage from physical units with reference radius `r₁` to the units in
which the reference radius is one, by any similarity of ratio `r₁⁻¹`. -/
theorem microExtendible_normalize (H : AmbientSpinSystem.{0,u} (Ambient d))
    (T : Similarity (Ambient d)) (g : GlobalState H.siteBasis) {micro r₁ : ℝ} (hr₁ : 0 < r₁)
    (hT : T.ratio = r₁⁻¹) (hg : MicroExtendible H g micro r₁) :
    MicroExtendible (similarSystem H T) g (micro / r₁) 1 := by
  have h := (microExtendible_similar_iff H T g (micro := micro) (r := r₁)).mpr hg
  rwa [hT, inv_mul_cancel₀ hr₁.ne', inv_mul_eq_div] at h

/-- The same labels and dimensions with a specified position map. -/
def withPosition (H : AmbientSpinSystem.{0,u} (Ambient d)) (p : H.Site → Ambient d)
    (hp : ∀ K : Set (Ambient d), IsCompact K → {i | p i ∈ K}.Finite) :
    AmbientSpinSystem.{0,u} (Ambient d) := ⟨H.Site, p, H.dim, H.dim_pos, hp⟩

/-- The microscopic hypothesis depends on the system only through its
position map. -/
theorem microExtendible_congr_position (H : AmbientSpinSystem.{0,u} (Ambient d))
    {p q : H.Site → Ambient d} (h : p = q)
    (hp : ∀ K : Set (Ambient d), IsCompact K → {i | p i ∈ K}.Finite)
    (hq : ∀ K : Set (Ambient d), IsCompact K → {i | q i ∈ K}.Finite)
    (g : GlobalState H.siteBasis) {micro r : ℝ} :
    MicroExtendible (withPosition H p hp) g micro r ↔ MicroExtendible (withPosition H q hq) g micro r := by
  subst h
  exact Iff.rfl

end Micro

section Reframe
variable {d : ℕ}

/-- The change of Euclidean frame is the similarity of ratio one. -/
theorem similarSystem_ofIsometry (H : AmbientSpinSystem.{0,u} (Ambient (d + 2)))
    (e : Ambient (d + 2) ≃ₗᵢ[ℝ] Ambient (d + 2)) :
    similarSystem H (Similarity.ofIsometry e) = Hairpin.reframe H e :=
  system_ext (funext fun i => Similarity.ofIsometry_apply e (H.position i)) _ _

/-- `Hairpin.microExtendible_reframe` in both directions, obtained as the
case of ratio one of scale covariance. -/
theorem microExtendible_reframe_iff (H : AmbientSpinSystem.{0,u} (Ambient (d + 2)))
    (e : Ambient (d + 2) ≃ₗᵢ[ℝ] Ambient (d + 2)) (g : GlobalState H.siteBasis) {micro r : ℝ} :
    MicroExtendible (Hairpin.reframe H e) g micro r ↔ MicroExtendible H g micro r := by
  have h := microExtendible_similar_iff H (Similarity.ofIsometry e) g (micro := micro) (r := r)
  have h1 : (Similarity.ofIsometry e).ratio * micro = micro := one_mul micro
  have h2 : (Similarity.ofIsometry e).ratio * r = r := one_mul r
  rw [h1, h2] at h
  have hc := microExtendible_congr_position H (p := fun i => e (H.position i))
    (q := fun i => Similarity.ofIsometry e (H.position i))
    (funext fun i => (Similarity.ofIsometry_apply e (H.position i)).symm)
    (Hairpin.reframe H e).finite_on_compact
    (similarSystem H (Similarity.ofIsometry e)).finite_on_compact g (micro := micro) (r := r)
  exact hc.trans h

end Reframe

section Dimension
variable {d : ℕ}

/-- The dimension of a ball of the moved system is that of the ball of the
original system with the scaled radius. -/
theorem card_regionBasis_similar (H : AmbientSpinSystem.{0,u} (Ambient d)) (T : Similarity (Ambient d))
    (x : Ambient d) (r : ℝ) :
    Fintype.card ((similarSystem H T).RegionBasis (ball (T x) (T.ratio * r)) isBounded_ball) =
      Fintype.card (H.RegionBasis (ball x r) isBounded_ball) :=
  congrArg (fun s : Finset H.Site => Fintype.card (FiniteSystem.Basis H.siteBasis s))
    (regionSites_similar_ball H T x r)

/-- A dimension bound on all unit balls gives a dimension bound on all balls
of any one given radius. The centers are arbitrary. -/
theorem exists_dimension_bound_radius (H : AmbientSpinSystem.{0,u} (Ambient d)) (D : ℕ)
    (bound : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) (ρ : ℝ) :
    ∃ K : ℕ, ∀ x, Fintype.card (H.RegionBasis (ball x ρ) isBounded_ball) ≤ K := by
  obtain ⟨K, hK⟩ := uniform_window_dimension H D bound ρ
  refine ⟨K, fun x => hK x _ fun i hi => ?_⟩
  exact ball_subset_closedBall ((H.mem_regionSites _ _ _).mp hi)

/-- **Transfer of the uniform local dimension bound.** A bound on all unit
balls of the original system gives a bound on all unit balls of the system
moved by any similarity. -/
theorem exists_unit_dimension_bound_similar (H : AmbientSpinSystem.{0,u} (Ambient d))
    (T : Similarity (Ambient d)) (D : ℕ)
    (bound : ∀ x, Fintype.card (H.RegionBasis (ball x 1) isBounded_ball) ≤ D) :
    ∃ K : ℕ, ∀ y, Fintype.card ((similarSystem H T).RegionBasis (ball y 1) isBounded_ball) ≤ K := by
  obtain ⟨K, hK⟩ := exists_dimension_bound_radius H D bound T.ratio⁻¹
  refine ⟨K, fun y => ?_⟩
  have h := card_regionBasis_similar H T (T.symm y) T.ratio⁻¹
  rw [T.apply_symm_apply, mul_inv_cancel₀ T.ratio_pos.ne'] at h
  rw [h]
  exact hK _

end Dimension

end ExtendibilityPaper.SectionNine.HairpinPhysicalScale

open Lean Elab Command in
run_cmd do
  for decl in #[``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.Similarity.symm_apply_apply,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.Similarity.apply_symm_apply,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.Similarity.dist_apply,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.Similarity.toHomeomorph,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.Similarity.image_ball,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.Similarity.image_thickening,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.similarSystem,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.similarSystem_symm_cancel,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.similarSystem_cancel_symm,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.imageConfiguration,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.configurationOfMap_similar,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.moveRecipe,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.moveRecipe_configuration,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.movePointRecipe,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.movePointRecipe_configuration,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.imageConfiguration_mem_scheduled,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.imageConfiguration_mem_scheduled_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.scheduled_similar_eq_image,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.ambientConfiguration_similar,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.regionSites_similar,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.regionSites_similar_ball,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.microExtendible_similar_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.microExtendible_normalize,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.microExtendible_congr_position,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.similarSystem_ofIsometry,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.microExtendible_reframe_iff,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.card_regionBasis_similar,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.exists_dimension_bound_radius,
      ``ExtendibilityPaper.SectionNine.HairpinPhysicalScale.exists_unit_dimension_bound_similar] do
    unless (← getEnv).contains decl do
      throwError "Unknown audited declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
