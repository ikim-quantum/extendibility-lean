import ExtendibilityPaper.Geometry.GraphLensGaussHomotopy

/-! The graph-lens Gauss map at every interior point is homotopic to the
identity of the parameter sphere. At the midpoint, linearly interpolating
the displacement with the sphere vector never reaches zero. A path of
interior observation points then gives the general case. No degree or
non-nullhomotopy theorem is assumed or asserted here. -/

noncomputable section
open Set Topology unitInterval

namespace ExtendibilityPaper.Geometry.MicroRecipe

variable {X : Type*} [TopologicalSpace X]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Moving the observation point along an avoiding path gives a genuine
homotopy of the normalized Gauss maps. -/
def gaussMapPathHomotopy (f : C(X, F)) {x y : F} (γ : Path x y)
    (hx : ∀ p, f p ≠ x) (hy : ∀ p, f p ≠ y)
    (havoid : ∀ t p, f p ≠ γ t) :
    ContinuousMap.Homotopy (gaussMap f x hx) (gaussMap f y hy) where
  toFun p := ⟨NormedSpace.normalize (f p.2 - γ p.1),
    NormedSpace.norm_normalize (sub_ne_zero.mpr (havoid p.1 p.2))⟩
  continuous_toFun := by
    have hd : Continuous (fun p : I × X => f p.2 - γ p.1) :=
      (f.continuous.comp continuous_snd).sub (γ.continuous.comp continuous_fst)
    exact ((hd.norm.inv₀ (fun p => norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (havoid p.1 p.2)))).smul hd).subtype_mk _
  map_zero_left p := by
    apply Subtype.ext
    change NormedSpace.normalize (f p - γ 0) = NormedSpace.normalize (f p - x)
    rw [γ.source]
  map_one_left p := by
    apply Subtype.ext
    change NormedSpace.normalize (f p - γ 1) = NormedSpace.normalize (f p - y)
    rw [γ.target]

namespace GraphLens

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The midpoint between the two sheets above the horizontal origin. -/
def midpoint (g : GraphLens E) : E × ℝ := (0, (g.lower 0 + g.upper 0) / 2)

omit [NormedSpace ℝ E] in
theorem euclideanSphereMap_ne_of_mem_interior (g : GraphLens E)
    (x : E × ℝ) (hx : x ∈ g.interior) (p : UnitSphere E) :
    g.euclideanSphereMap p ≠ WithLp.toLp 2 x := by
  intro he
  have hn : x ∉ Set.range (graphSphereMap g.lower g.upper) := by
    rw [range_graphSphereMap g.boundary_eq]
    exact g.interior_subset_compl_sheets hx
  exact hn ⟨p, WithLp.toLp_injective 2 he⟩

/-- The literal normalized Euclidean displacement from an interior point. -/
def interiorGaussMap (g : GraphLens E) (x : E × ℝ) (hx : x ∈ g.interior) :
    C(UnitSphere E, UnitSphere E) :=
  gaussMap g.euclideanSphereMap (WithLp.toLp 2 x)
    (g.euclideanSphereMap_ne_of_mem_interior x hx)

/-- The unnormalized interpolation keeps the horizontal coordinate fixed. -/
def midpointVector (g : GraphLens E) (t : I) (p : UnitSphere E) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (p.val.fst,
    (1 - t.val) * ((g.euclideanSphereMap p).snd - g.midpoint.2) + t.val * p.val.snd)

theorem midpointVector_eq (g : GraphLens E) (t : I) (p : UnitSphere E) :
    g.midpointVector t p =
      (1 - t.val) • (g.euclideanSphereMap p - WithLp.toLp 2 g.midpoint) + t.val • p.val := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · change p.val.fst = (1 - t.val) • (p.val.fst - 0) + t.val • p.val.fst
    rw [sub_zero, ← add_smul]
    simp
  · rfl

theorem continuous_midpointVector (g : GraphLens E) :
    Continuous (fun p : I × UnitSphere E => g.midpointVector p.1 p.2) := by
  have he : (fun p : I × UnitSphere E => g.midpointVector p.1 p.2) =
      (fun p => (1 - p.1.val) •
        (g.euclideanSphereMap p.2 - WithLp.toLp 2 g.midpoint) + p.1.val • p.2.val) :=
    funext (fun p => g.midpointVector_eq p.1 p.2)
  rw [he]
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      ((g.euclideanSphereMap.continuous.comp continuous_snd).sub continuous_const)).add
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd))

omit [NormedSpace ℝ E] in
/-- If interpolation vanished, its horizontal coordinate would be zero;
at either pole its vertical terms have the same strict sign. -/
theorem midpointVector_ne_zero (g : GraphLens E) (t : I) (p : UnitSphere E) :
    g.midpointVector t p ≠ 0 := by
  intro hz
  have hx := congrArg (fun v : WithLp 2 (E × ℝ) => v.fst) hz
  change p.val.fst = 0 at hx
  have hy := congrArg (fun v : WithLp 2 (E × ℝ) => v.snd) hz
  change (1 - t.val) *
    ((if p.val.snd ≤ 0 then g.lower p.val.fst else g.upper p.val.fst) -
      (g.lower 0 + g.upper 0) / 2) + t.val * p.val.snd = 0 at hy
  have hs := sphere_norm_sq p
  rw [hx, norm_zero] at hs
  have hgap := g.interior_lt 0 (by simp)
  rcases le_or_gt p.val.snd 0 with hp | hp
  · rw [ite_eq_left hp, hx] at hy
    have hp' : p.val.snd < 0 := by nlinarith
    have hg : g.lower 0 - (g.lower 0 + g.upper 0) / 2 < 0 := by linarith
    by_cases ht : t.val = 1
    · rw [ht] at hy
      norm_num at hy
      exact hp'.ne hy
    · have ht' : t.val < 1 := lt_of_le_of_ne t.property.2 ht
      have h₁ := mul_neg_of_pos_of_neg (sub_pos.mpr ht') hg
      have h₂ := mul_nonpos_of_nonneg_of_nonpos t.property.1 hp
      linarith
  · rw [ite_eq_right hp.not_ge, hx] at hy
    have hg : 0 < g.upper 0 - (g.lower 0 + g.upper 0) / 2 := by linarith
    by_cases ht : t.val = 1
    · rw [ht] at hy
      norm_num at hy
      exact hp.ne' hy
    · have ht' : t.val < 1 := lt_of_le_of_ne t.property.2 ht
      have h₁ := mul_pos (sub_pos.mpr ht') hg
      have h₂ := mul_nonneg t.property.1 hp.le
      linarith

/-- Explicit normalized straight-line homotopy from the midpoint Gauss
map to the identity of the unit sphere. -/
def midpointGaussHomotopy (g : GraphLens E) : ContinuousMap.Homotopy
    (g.interiorGaussMap g.midpoint g.midpoint_mem_interior)
    (ContinuousMap.id (UnitSphere E)) where
  toFun p := ⟨NormedSpace.normalize (g.midpointVector p.1 p.2),
    NormedSpace.norm_normalize (g.midpointVector_ne_zero p.1 p.2)⟩
  continuous_toFun := by
    exact ((g.continuous_midpointVector.norm.inv₀
      (fun p => norm_ne_zero_iff.mpr (g.midpointVector_ne_zero p.1 p.2))).smul
        g.continuous_midpointVector).subtype_mk _
  map_zero_left p := by
    apply Subtype.ext
    change NormedSpace.normalize (g.midpointVector 0 p) =
      NormedSpace.normalize (g.euclideanSphereMap p - WithLp.toLp 2 g.midpoint)
    rw [g.midpointVector_eq]
    simp
  map_one_left p := by
    apply Subtype.ext
    change NormedSpace.normalize (g.midpointVector 1 p) = p.val
    rw [g.midpointVector_eq]
    simpa using NormedSpace.normalize_eq_self_of_norm_eq_one p.property

theorem interiorGaussMap_midpoint_homotopic_id (g : GraphLens E) :
    (g.interiorGaussMap g.midpoint g.midpoint_mem_interior).Homotopic
      (ContinuousMap.id (UnitSphere E)) := ⟨g.midpointGaussHomotopy⟩

/-- Every interior observation point has a Gauss map homotopic to the
identity, by a path inside the actual strict lens. -/
theorem interiorGaussMap_homotopic_id (g : GraphLens E) (x : E × ℝ)
    (hx : x ∈ g.interior) :
    (g.interiorGaussMap x hx).Homotopic (ContinuousMap.id (UnitSphere E)) := by
  obtain ⟨γ, hγ⟩ := g.isPathConnected_interior.joinedIn x hx
    g.midpoint g.midpoint_mem_interior
  let δ := γ.map (WithLp.prod_continuous_toLp 2 E ℝ)
  have hm : (g.interiorGaussMap x hx).Homotopic
      (g.interiorGaussMap g.midpoint g.midpoint_mem_interior) := by
    refine ⟨gaussMapPathHomotopy g.euclideanSphereMap δ
      (g.euclideanSphereMap_ne_of_mem_interior x hx)
      (g.euclideanSphereMap_ne_of_mem_interior g.midpoint g.midpoint_mem_interior) ?_⟩
    intro t p
    exact g.euclideanSphereMap_ne_of_mem_interior (γ t) (hγ t) p
  exact hm.trans g.interiorGaussMap_midpoint_homotopic_id

end GraphLens
end ExtendibilityPaper.Geometry.MicroRecipe

open Lean Elab Command in
run_cmd do
  for decl in #[
      ``ExtendibilityPaper.Geometry.MicroRecipe.gaussMapPathHomotopy,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.midpointVector_eq,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.midpointVector_ne_zero,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.midpointGaussHomotopy,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.interiorGaussMap_midpoint_homotopic_id,
      ``ExtendibilityPaper.Geometry.MicroRecipe.GraphLens.interiorGaussMap_homotopic_id] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on forbidden axiom {ax}"
