import ExtendibilityPaper.Geometry.HalfLipschitzPairNormalizedConfiguration
import ExtendibilityPaper.Geometry.SphereIdNotNullhomotopic

/-! # The Gauss map of a half-Lipschitz hemisphere pair

For a half-Lipschitz hemisphere pair `p` and a point `x` off its glued sphere, the point lies in
`p.interior` (the bounded-complementary-component locus) iff the normalized-displacement (Gauss)
map of the sphere at `x` is not nullhomotopic; at interior points the Gauss map is homotopic to a
homeomorphism of the parameter sphere onto the target sphere.

The proof transports the graph-lens statements
(`GraphLens.mem_interior_iff_not_nullhomotopic`, `GraphLens.interiorGaussMap_homotopic_id`)
through the actual normalization (a similarity and a linear isometry), the near-identity base
chart (compared with the identity by a Gauss-map-preserving linear homotopy of injective maps),
and a reparametrization of the sphere (a homeomorphism, since both parametrizations are
embeddings of a compact space with the same image).

The sphere map is taken as an arbitrary continuous `sp` agreeing with the literal glued map,
so the statements apply to any continuous presentation of it.
-/

noncomputable section
open Set Metric Topology unitInterval
open scoped NNReal
namespace ExtendibilityPaper.Geometry.MicroRecipe

/-- A homeomorphism as a bundled continuous map. -/
def homeoCM {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ B) : C(A, B) :=
  ⟨e, e.continuous⟩

/-! ### Generic transport lemmas -/

section Generic

variable {X : Type*} [TopologicalSpace X]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A continuous family of injective maps, starting at the identity, deforms the Gauss map of
`sp` at `x` into the Gauss map of the image sphere at the image point. -/
theorem gaussMap_homotopic_of_family (sp τ : C(X, W)) (x y : W) (Φ : I → W → W)
    (hΦ : Continuous (fun q : I × W => Φ q.1 q.2))
    (hinj : ∀ t, Function.Injective (Φ t))
    (h0 : ∀ w, Φ 0 w = w) (h1sp : ∀ q, Φ 1 (sp q) = τ q) (h1x : Φ 1 x = y)
    (hx : ∀ q, sp q ≠ x) (hy : ∀ q, τ q ≠ y) :
    (gaussMap sp x hx).Homotopic (gaussMap τ y hy) := by
  have hne : ∀ (t : I) (q : X), Φ t (sp q) - Φ t x ≠ 0 :=
    fun t q h => hx q (hinj t (sub_eq_zero.mp h))
  have hd : Continuous (fun r : I × X => Φ r.1 (sp r.2) - Φ r.1 x) :=
    (hΦ.comp (continuous_fst.prodMk (sp.continuous.comp continuous_snd))).sub
      (hΦ.comp (continuous_fst.prodMk continuous_const))
  refine ⟨{
    toFun := fun r => ⟨NormedSpace.normalize (Φ r.1 (sp r.2) - Φ r.1 x),
      NormedSpace.norm_normalize (hne r.1 r.2)⟩
    continuous_toFun := ((hd.norm.inv₀ (fun r => norm_ne_zero_iff.mpr (hne r.1 r.2))).smul
      hd).subtype_mk _
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro q
    apply Subtype.ext
    change NormedSpace.normalize (Φ 0 (sp q) - Φ 0 x) = NormedSpace.normalize (sp q - x)
    rw [h0, h0]
  · intro q
    apply Subtype.ext
    change NormedSpace.normalize (Φ 1 (sp q) - Φ 1 x) = NormedSpace.normalize (τ q - y)
    rw [h1sp, h1x]

/-- Precomposition: a Gauss map of a reparametrized sphere. -/
theorem gaussMap_comp (sp : C(X, W)) {X' : Type*} [TopologicalSpace X'] (κ : C(X', X))
    (x : W) (hx : ∀ q, sp q ≠ x) (hx' : ∀ q, (sp.comp κ) q ≠ x) :
    gaussMap (sp.comp κ) x hx' = (gaussMap sp x hx).comp κ := rfl

end Generic

/-! ### Linear isometries of unit spheres -/

section IsometrySphere

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A linear isometric equivalence restricts to a homeomorphism of unit spheres. -/
def sphereHomeoOfIsometry (J : V ≃ₗᵢ[ℝ] W) :
    {v : V // ‖v‖ = 1} ≃ₜ {w : W // ‖w‖ = 1} :=
  J.toHomeomorph.subtype (fun v => by simp)

@[simp] theorem sphereHomeoOfIsometry_apply (J : V ≃ₗᵢ[ℝ] W) (v : {v : V // ‖v‖ = 1}) :
    (sphereHomeoOfIsometry J v).val = J v.val := rfl

theorem normalize_isometry (J : V ≃ₗᵢ[ℝ] W) (v : V) :
    NormedSpace.normalize (J v) = J (NormedSpace.normalize v) := by
  simp [NormedSpace.normalize, J.norm_map, map_smul]

variable {X : Type*} [TopologicalSpace X]

/-- The Gauss map of an isometric, positively scaled copy of a sphere at the corresponding
point is the original Gauss map followed by the isometry on unit spheres. -/
theorem gaussMap_scale_isometry (sr : C(X, V)) (xr : V) (hr : ∀ q, sr q ≠ xr)
    (J : V ≃ₗᵢ[ℝ] W) (c : ℝ) (hc : 0 < c) (sp : C(X, W)) (x : W)
    (hs : ∀ q, sp q = c • J (sr q)) (hx : x = c • J xr) (hav : ∀ q, sp q ≠ x) :
    gaussMap sp x hav = (homeoCM (sphereHomeoOfIsometry J)).comp (gaussMap sr xr hr) := by
  ext q
  change NormedSpace.normalize (sp q - x) = J (NormedSpace.normalize (sr q - xr))
  rw [hs, hx, ← smul_sub, ← map_sub, NormedSpace.normalize_smul_of_pos hc, normalize_isometry]

end IsometrySphere

/-! ### The base-chart deformation -/

section BaseFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear deformation, in the Euclidean sum, from the identity (`t = 0`) to the base chart `b`
with vertical scaling by `4` (`t = 1`). -/
def baseFamily (b : E → E) (t : I) (w : WithLp 2 (E × ℝ)) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (w.fst + (t : ℝ) • (b w.fst - w.fst), (1 + 3 * (t : ℝ)) * w.snd)

theorem continuous_baseFamily {b : E → E} (hb : Continuous b) :
    Continuous (fun q : I × WithLp 2 (E × ℝ) => baseFamily b q.1 q.2) := by
  have h1 : Continuous (fun q : I × WithLp 2 (E × ℝ) => q.2.fst) :=
    (WithLp.continuous_fst 2 E ℝ).comp continuous_snd
  have h2 : Continuous (fun q : I × WithLp 2 (E × ℝ) => q.2.snd) :=
    (WithLp.continuous_snd 2 E ℝ).comp continuous_snd
  have h3 : Continuous (fun q : I × WithLp 2 (E × ℝ) => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  exact (WithLp.prod_continuous_toLp 2 E ℝ).comp
    ((h1.add (h3.smul ((hb.comp h1).sub h1))).prodMk
      ((continuous_const.add (continuous_const.mul h3)).mul h2))

theorem baseFamily_zero (b : E → E) (w : WithLp 2 (E × ℝ)) : baseFamily b 0 w = w := by
  simp [baseFamily]
  rfl

theorem baseFamily_one (b : E → E) (w : WithLp 2 (E × ℝ)) :
    baseFamily b 1 w = WithLp.toLp 2 (b w.fst, 4 * w.snd) := by
  simp only [baseFamily]
  norm_num

theorem baseFamily_injective {b : E → E} (hb : LipschitzWith (1 / 2) (fun x => b x - x)) (t : I) :
    Function.Injective (baseFamily b t) := by
  intro u w h
  have h' := WithLp.toLp_injective 2 h
  rw [Prod.mk.injEq] at h'
  obtain ⟨h1, h2⟩ := h'
  have hpos : (1 + 3 * (t : ℝ)) ≠ 0 := by
    have := t.2.1
    positivity
  have hs : u.snd = w.snd := mul_left_cancel₀ hpos h2
  have ht0 : (0 : ℝ) ≤ t := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hd : dist (b u.fst - u.fst) (b w.fst - w.fst) ≤ 1 / 2 * dist u.fst w.fst := by
    simpa using hb.dist_le_mul u.fst w.fst
  have heq : u.fst - w.fst =
      -((t : ℝ) • ((b u.fst - u.fst) - (b w.fst - w.fst))) := by
    have e1 : u.fst - w.fst = (u.fst + (t : ℝ) • (b u.fst - u.fst)) -
        (w.fst + (t : ℝ) • (b w.fst - w.fst)) -
        (t : ℝ) • ((b u.fst - u.fst) - (b w.fst - w.fst)) := by module
    rw [e1, h1, sub_self, zero_sub]
  have hn : ‖u.fst - w.fst‖ ≤ 1 / 2 * ‖u.fst - w.fst‖ := by
    rw [dist_eq_norm, dist_eq_norm] at hd
    calc ‖u.fst - w.fst‖ = (t : ℝ) * ‖(b u.fst - u.fst) - (b w.fst - w.fst)‖ := by
          rw [heq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      _ ≤ 1 * (1 / 2 * ‖u.fst - w.fst‖) := mul_le_mul ht1 hd (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hz : ‖u.fst - w.fst‖ = 0 := by
    have := norm_nonneg (u.fst - w.fst)
    linarith
  have hf : u.fst = w.fst := sub_eq_zero.mp (norm_eq_zero.mp hz)
  exact WithLp.ofLp_injective 2 (Prod.ext hf hs)

end BaseFamily

/-! ### Reparametrizations of embedded spheres -/

section Reparam

/-- Two injective continuous parametrizations of the same compact set differ by a
self-homeomorphism of the parameter space. -/
theorem exists_reparam_homeo {S W : Type*} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace W] [T2Space W] (s1 s2 : C(S, W))
    (h1 : Function.Injective s1) (h2 : Function.Injective s2)
    (hr : Set.range s1 = Set.range s2) :
    ∃ κ : S ≃ₜ S, ∀ z, s1 (κ z) = s2 z := by
  let e1 : S ≃ₜ Set.range s1 := (s1.continuous.isClosedEmbedding h1).isEmbedding.toHomeomorph
  let e2 : S ≃ₜ Set.range s2 := (s2.continuous.isClosedEmbedding h2).isEmbedding.toHomeomorph
  refine ⟨e2.trans ((Homeomorph.setCongr hr.symm).trans e1.symm), fun z => ?_⟩
  have h := e1.apply_symm_apply (Homeomorph.setCongr hr.symm (e2 z))
  have h' := congrArg Subtype.val h
  exact h'

variable {E F : Type*} [NormedAddCommGroup E]

/-- The image of the glued sphere map is the union of the two closed sheets. -/
theorem range_gluedDiskSphereMap (lower upper : E → F)
    (hrim : ∀ x, ‖x‖ = 1 → lower x = upper x) :
    Set.range (gluedDiskSphereMap lower upper) =
      lower '' closedBall (0 : E) 1 ∪ upper '' closedBall (0 : E) 1 := by
  apply Subset.antisymm
  · rintro z ⟨v, rfl⟩
    have hv : v.val.fst ∈ closedBall (0 : E) 1 :=
      mem_closedBall_zero_iff.mpr (sphere_fst_norm_le v)
    change (if v.val.snd ≤ 0 then lower v.val.fst else upper v.val.fst) ∈ _
    split
    · exact Or.inl ⟨v.val.fst, hv, rfl⟩
    · exact Or.inr ⟨v.val.fst, hv, rfl⟩
  · rintro z (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact ⟨lowerSpherePoint x (mem_closedBall_zero_iff.mp hx),
        gluedDiskSphereMap_lowerSpherePoint lower upper x _⟩
    · exact ⟨upperSpherePoint x (mem_closedBall_zero_iff.mp hx),
        gluedDiskSphereMap_upperSpherePoint lower upper hrim x _⟩

end Reparam

/-! ### The Gauss map of a half-Lipschitz pair -/

namespace HalfLipschitzPair
open NormalizedSmoothReplacement SmoothedRoundedLens

variable {n : ℕ} {R : ℝ} (p : HalfLipschitzPair n R)

theorem coordinateSimilarity_ambientEquiv
    (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1)) (w : WithLp 2 (Ambient n × ℝ)) :
    p.coordinateSimilarity J (ambientEquiv n w) = p.scale • J w := by
  rw [coordinateSimilarity_apply]
  simp [coordinateRotation]

/-- Core of the Gauss-map analysis: the Gauss map of the physical sphere at `x` is, after
a reparametrization `κ` of the parameter sphere and a linear isometry `J`, either homotopic to
`J ∘ κ` (when `x` is in the interior) or nullhomotopic (when it is not). -/
theorem gaussMap_core (sp : C(UnitSphere (Ambient n), Ambient (n+1)))
    (hsp : ∀ z, sp z = gluedDiskSphereMap p.lower p.upper z)
    (x : Ambient (n+1)) (hav : ∀ z, sp z ≠ x) :
    ∃ (J : WithLp 2 (Ambient n × ℝ) ≃ₗᵢ[ℝ] Ambient (n+1))
      (κ : UnitSphere (Ambient n) ≃ₜ UnitSphere (Ambient n)),
      (x ∈ p.interior →
        (gaussMap sp x hav).Homotopic
          ((homeoCM (sphereHomeoOfIsometry J)).comp (homeoCM κ))) ∧
      (x ∉ p.interior → (gaussMap sp x hav).Nullhomotopic) := by
  obtain ⟨J, -, hf, hg, hfg, horder⟩ := p.exists_orderedIsometricRoundedLensData
  have hc := p.scale_pos
  let e := maxFrameOfIsometry J
  let f := p.coordinateSheet e p.lower
  let g := p.coordinateSheet e p.upper
  -- rescaled sphere and point in raw coordinates
  let sr : C(UnitSphere (Ambient n), WithLp 2 (Ambient n × ℝ)) :=
    ⟨fun z => J.symm (p.scale⁻¹ • sp z),
      by fun_prop⟩
  let xr : WithLp 2 (Ambient n × ℝ) := J.symm (p.scale⁻¹ • x)
  have hsr : ∀ q, sp q = p.scale • J (sr q) := by
    intro q
    change sp q = p.scale • J (J.symm (p.scale⁻¹ • sp q))
    rw [J.apply_symm_apply, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hxr : x = p.scale • J xr := by
    change x = p.scale • J (J.symm (p.scale⁻¹ • x))
    rw [J.apply_symm_apply, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hrne : ∀ q, sr q ≠ xr := by
    intro q h
    apply hav q
    rw [hsr q, h, ← hxr]
  have hsrg : ∀ z, sr z = WithLp.toLp 2 (gluedDiskSphereMap f g z) := by
    intro z
    change J.symm (p.scale⁻¹ • sp z) = _
    rw [hsp z, p.coordinateSheets_sphere e z]
    rfl
  -- the raw graph lens
  let L := rawCoordinateLens hf hg hfg horder
  let Ψ : WithLp 2 (Ambient n × ℝ) ≃ₜ WithLp 2 (Ambient n × ℝ) :=
    (WithLp.homeomorphProd 2 (Ambient n) ℝ).trans (rawCoordinateHomeomorph hf)
  have hΨ : ∀ w : WithLp 2 (Ambient n × ℝ),
      Ψ w = WithLp.toLp 2 (diskSheetBase f w.fst, 4 * w.snd) := fun w => rfl
  let sΨ : C(UnitSphere (Ambient n), WithLp 2 (Ambient n × ℝ)) :=
    (homeoCM Ψ).comp L.euclideanSphereMap
  have hLinj : Function.Injective L.euclideanSphereMap := fun a b h =>
    injective_graphSphereMap L.interior_lt (WithLp.toLp_injective 2 h)
  have hΨinj : Function.Injective sΨ := Ψ.injective.comp hLinj
  have hrinj : Function.Injective sr := by
    intro a b h
    rw [hsrg, hsrg] at h
    exact p.coordinateSheets_sphere_injective e (WithLp.toLp_injective 2 h)
  have hrange : Set.range sΨ = Set.range sr := by
    have h1 : Set.range sr = WithLp.toLp 2 '' (f '' closedBall (0 : Ambient n) 1 ∪
        g '' closedBall (0 : Ambient n) 1) := by
      rw [← range_gluedDiskSphereMap f g
        (fun x hx => hfg (mem_sphere_zero_iff_norm.mpr hx)), ← Set.range_comp]
      exact congrArg Set.range (funext hsrg)
    have h2 : (sΨ : UnitSphere (Ambient n) → WithLp 2 (Ambient n × ℝ)) =
        (rawCoordinateHomeomorph hf) ∘ graphSphereMap L.lower L.upper := funext fun z => rfl
    rw [h1, h2, Set.range_comp, range_graphSphereMap L.boundary_eq,
      ← rawCoordinateHomeomorph_sheets hf hg hfg horder]
    rfl
  let _ : CompactSpace (UnitSphere (Ambient n)) :=
    isCompact_iff_compactSpace.mp (isCompact_unitSphere (E := Ambient n))
  obtain ⟨κ, hκ⟩ := exists_reparam_homeo sΨ sr hΨinj hrinj hrange
  have hΨne : ∀ q, sΨ q ≠ xr := by
    intro q h
    apply hrne (κ.symm q)
    rw [← hκ (κ.symm q), κ.apply_symm_apply]
    exact h
  -- the point in lens coordinates
  let xL' : Ambient n × ℝ := (rawCoordinateHomeomorph hf).symm xr
  let xL : WithLp 2 (Ambient n × ℝ) := WithLp.toLp 2 xL'
  have hΨxL : Ψ xL = xr := (rawCoordinateHomeomorph hf).apply_symm_apply xr
  have hLne : ∀ q, L.euclideanSphereMap q ≠ xL := by
    intro q h
    apply hΨne q
    change Ψ (L.euclideanSphereMap q) = xr
    rw [h, hΨxL]
  -- deformation from the lens Gauss map to the one of the image sphere
  have hb : LipschitzWith (1 / 2) (fun y => diskSheetBase f y - y) :=
    diskSheetBase_lipschitz_deviation hf
  have hbc : Continuous (diskSheetBase f) := by
    have := hb.continuous.add (continuous_id (X := Ambient n))
    exact this.congr (fun y => sub_add_cancel _ _)
  have hLΨ : (gaussMap L.euclideanSphereMap xL hLne).Homotopic (gaussMap sΨ xr hΨne) := by
    refine gaussMap_homotopic_of_family L.euclideanSphereMap sΨ xL xr
      (baseFamily (diskSheetBase f)) (continuous_baseFamily hbc) (baseFamily_injective hb)
      (baseFamily_zero _) (fun q => ?_) ?_ hLne hΨne
    · rw [baseFamily_one]; rfl
    · rw [baseFamily_one, ← hΨxL]; rfl
  have hRΨ : gaussMap sr xr hrne = (gaussMap sΨ xr hΨne).comp (homeoCM κ) := by
    ext z
    change NormedSpace.normalize (sr z - xr) = NormedSpace.normalize (sΨ (κ z) - xr)
    rw [hκ z]
  have hphys : gaussMap sp x hav =
      (homeoCM (sphereHomeoOfIsometry J)).comp (gaussMap sr xr hrne) :=
    gaussMap_scale_isometry sr xr hrne J p.scale hc sp x hsr hxr hav
  -- membership in the interior, transported
  have hmem : x ∈ p.interior ↔ xL' ∈ L.interior := by
    rw [← p.coordinateInterior_physical J hf hg horder]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, hxe⟩
      rw [p.coordinateSimilarity_ambientEquiv] at hxe
      have hw' : xr = w := by
        change J.symm (p.scale⁻¹ • x) = w
        rw [← hxe, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, J.symm_apply_apply]
      rw [← rawCoordinateHomeomorph_interior hf hg hfg horder] at hw
      obtain ⟨y, hy, hyw⟩ := hw
      have : y = xL' := by
        apply (rawCoordinateHomeomorph hf).injective
        rw [hyw]
        exact (((rawCoordinateHomeomorph hf).apply_symm_apply xr).trans hw').symm
      rw [← this]
      exact hy
    · intro h
      refine ⟨ambientEquiv n xr, ⟨xr, ?_, rfl⟩, ?_⟩
      · rw [← rawCoordinateHomeomorph_interior hf hg hfg horder]
        exact ⟨xL', h, (rawCoordinateHomeomorph hf).apply_symm_apply xr⟩
      · rw [p.coordinateSimilarity_ambientEquiv]
        exact hxr.symm
  refine ⟨J, κ, fun hx => ?_, fun hx => ?_⟩
  · have hLint : xL' ∈ L.interior := hmem.mp hx
    have h1 : (gaussMap L.euclideanSphereMap xL hLne).Homotopic
        (ContinuousMap.id (UnitSphere (Ambient n))) :=
      L.interiorGaussMap_homotopic_id xL' hLint
    have h2 : (gaussMap sΨ xr hΨne).Homotopic (ContinuousMap.id (UnitSphere (Ambient n))) :=
      hLΨ.symm.trans h1
    rw [hphys, hRΨ]
    exact (ContinuousMap.Homotopic.refl (homeoCM (sphereHomeoOfIsometry J))).comp
      (h2.comp (ContinuousMap.Homotopic.refl (homeoCM κ)))
  · have hLnull : (gaussMap L.euclideanSphereMap xL hLne).Nullhomotopic := by
      by_contra hn
      exact hx (hmem.mpr ((L.mem_interior_iff_not_nullhomotopic xL' hLne).mpr hn))
    obtain ⟨y, hy⟩ := hLnull
    have hΨnull : (gaussMap sΨ xr hΨne).Nullhomotopic := ⟨y, hLΨ.symm.trans hy⟩
    rw [hphys, hRΨ]
    exact (hΨnull.comp_left (homeoCM κ)).comp_right _


/-- The canonical homeomorphism from the parameter sphere `S^n ⊂ ℝⁿ × ℝ` to the unit sphere of the
ambient space `ℝⁿ⁺¹`, induced by the project's fixed orthonormal identification. -/
def sphereHomeoAmbient (n : ℕ) :
    UnitSphere (Ambient n) ≃ₜ {v : Ambient (n+1) // ‖v‖ = 1} :=
  sphereHomeoOfIsometry (SmoothedRoundedLens.ambientEquiv n)

theorem not_nullhomotopic_homeoCM {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (T : A ≃ₜ B) (h : ¬ (ContinuousMap.id A).Nullhomotopic) :
    ¬ (homeoCM T).Nullhomotopic := by
  intro hn
  apply h
  have := hn.comp_right (homeoCM T.symm)
  convert this using 1
  ext z
  simp [homeoCM]

/-- A point of the ambient space avoiding the glued sphere map when it is off the boundary. -/
theorem sphere_ne_of_not_mem_boundary
    (sp : C(UnitSphere (Ambient n), Ambient (n+1)))
    (hsp : ∀ z, sp z = gluedDiskSphereMap p.lower p.upper z)
    {x : Ambient (n+1)} (hx : x ∉ p.boundary) : ∀ z, sp z ≠ x := by
  intro z h
  apply hx
  have hmem : sp z ∈ Set.range (gluedDiskSphereMap p.lower p.upper) := ⟨z, (hsp z).symm⟩
  rw [range_gluedDiskSphereMap p.lower p.upper
    (fun x hx => p.rim (mem_sphere_zero_iff_norm.mpr hx))] at hmem
  rw [← h]
  exact hmem

/-- **Linking criterion (I1).** For a half-Lipschitz hemisphere pair `p` and a point `x` off its
glued sphere, `x` lies in the intrinsic interior `p.interior` iff the Gauss map
`z ↦ (σ z - x)/‖σ z - x‖` of the sphere is not nullhomotopic. -/
theorem mem_interior_iff_not_nullhomotopic
    (sp : C(UnitSphere (Ambient n), Ambient (n+1)))
    (hsp : ∀ z, sp z = gluedDiskSphereMap p.lower p.upper z)
    (x : Ambient (n+1)) (hav : ∀ z, sp z ≠ x) :
    x ∈ p.interior ↔ ¬ (gaussMap sp x hav).Nullhomotopic := by
  obtain ⟨J, κ, h1, h2⟩ := p.gaussMap_core sp hsp x hav
  constructor
  · intro hx hn
    obtain ⟨y, hy⟩ := hn
    have hT : (homeoCM (κ.trans (sphereHomeoOfIsometry J))).Nullhomotopic :=
      ⟨y, (h1 hx).symm.trans hy⟩
    exact not_nullhomotopic_homeoCM _ not_nullhomotopic_id_unitSphere hT
  · intro hn
    by_contra hx
    exact hn (h2 hx)

/-- At an interior point the Gauss map is homotopic to a homeomorphism of the target sphere
composed with the canonical homeomorphism `sphereHomeoAmbient n` of the parameter sphere onto the
unit sphere of the ambient space. -/
theorem exists_homeomorph_homotopic_gaussMap
    (sp : C(UnitSphere (Ambient n), Ambient (n+1)))
    (hsp : ∀ z, sp z = gluedDiskSphereMap p.lower p.upper z)
    (x : Ambient (n+1)) (hav : ∀ z, sp z ≠ x) (hx : x ∈ p.interior) :
    ∃ L : {v : Ambient (n+1) // ‖v‖ = 1} ≃ₜ {v : Ambient (n+1) // ‖v‖ = 1},
      (gaussMap sp x hav).Homotopic
        ((homeoCM L).comp (homeoCM (sphereHomeoAmbient n))) := by
  obtain ⟨J, κ, h1, -⟩ := p.gaussMap_core sp hsp x hav
  refine ⟨(sphereHomeoAmbient n).symm.trans (κ.trans (sphereHomeoOfIsometry J)), ?_⟩
  have : (homeoCM ((sphereHomeoAmbient n).symm.trans (κ.trans (sphereHomeoOfIsometry J)))).comp
      (homeoCM (sphereHomeoAmbient n)) =
      (homeoCM (sphereHomeoOfIsometry J)).comp (homeoCM κ) := by
    ext z
    simp [homeoCM]
  rw [this]
  exact h1 hx

/-- The same criterion for points off the boundary sphere `p.boundary`. -/
theorem mem_interior_iff_not_nullhomotopic_of_not_mem_boundary
    (sp : C(UnitSphere (Ambient n), Ambient (n+1)))
    (hsp : ∀ z, sp z = gluedDiskSphereMap p.lower p.upper z)
    (x : Ambient (n+1)) (hx : x ∉ p.boundary) :
    x ∈ p.interior ↔
      ¬ (gaussMap sp x (p.sphere_ne_of_not_mem_boundary sp hsp hx)).Nullhomotopic :=
  p.mem_interior_iff_not_nullhomotopic sp hsp x _

end HalfLipschitzPair

end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.gaussMap_homotopic_of_family,
      ``ExtendibilityPaper.Geometry.MicroRecipe.exists_reparam_homeo,
      ``ExtendibilityPaper.Geometry.MicroRecipe.range_gluedDiskSphereMap,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.gaussMap_core,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.mem_interior_iff_not_nullhomotopic,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.exists_homeomorph_homotopic_gaussMap,
      ``ExtendibilityPaper.Geometry.MicroRecipe.HalfLipschitzPair.mem_interior_iff_not_nullhomotopic_of_not_mem_boundary] do
    unless (← getEnv).contains decl do
      throwError "Missing required declaration {decl}"
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
